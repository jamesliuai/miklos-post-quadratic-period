#!/usr/bin/env python3
"""Analyze existing c=k(a+b) cycles; no new seed search.

Diagonal run constraints are exact consequences of the original recurrence.
This script checks their statistics and tests a proposed rod compression.
"""
import collections
import json
import math
import random
from pathlib import Path


def cycle(record):
    a, b, c, p = (record[x] for x in ('a', 'b', 'c', 'period'))
    data = bytearray(int(x) for x in record['seed'])
    for i in range(c, c+p):
        data.append(1-(data[i-a] & data[i-b] & data[i-c]))
    word = data[c:]
    assert all(word[i] == 1-(word[(i-a)%p]&word[(i-b)%p]&word[(i-c)%p]) for i in range(p))
    return word


def profile(record):
    a, b, c, p = (record[x] for x in ('a', 'b', 'c', 'period'))
    s, k = a+b, c//(a+b)
    assert c == k*s
    word = cycle(record)
    zeros = [i for i,x in enumerate(word) if not x]
    starts = {i for i in zeros if word[(i-s)%p]}
    ends = {i for i in zeros if word[(i+s)%p]}
    assert {(i-(k-1)*s)%p for i in ends} == starts
    runs = collections.Counter()
    for i in starts:
        length = 1
        while not word[(i+length*s)%p]:
            length += 1
            assert length <= k
        runs[length] += 1
    # On each diagonal orbit, the count of starts in the preceding k sites
    # minus the current losing bit is invariant.  Nonzero values obstruct
    # compression into disjoint length-k rods.
    windings = []
    for i in range(math.gcd(s,p)):
        h = sum((i-j*s)%p in starts for j in range(k)) - (not word[i])
        windings.append(h)
    return {'a':a,'b':b,'c':c,'period':p,'k':k,'zeros':len(zeros),
            'starts':len(starts),'runs':dict(runs),'windings':windings}


def main():
    records = [json.loads(x) for x in Path('results/perturb_multiples.jsonl').read_text().splitlines()]
    rng = random.Random(71283)
    chosen = sorted(records,key=lambda x:x['period']/x['c']**2,reverse=True)[:20]
    chosen += rng.sample(records,min(300,len(records)))
    out = []
    for i, record in enumerate(chosen):
        result = profile(record)
        out.append(result)
        if any(j != result['k'] for j in result['runs']):
            print('NONROD',json.dumps(result),flush=True)
        if i%50 == 0:
            print('CHECKED',i,flush=True)
    Path('results/nonadditive_diagonal.json').write_text(json.dumps(out,indent=2)+'\n')
    print('TOTAL',len(out),'NONROD',sum(any(j!=x['k'] for j in x['runs']) for x in out),flush=True)

if __name__ == '__main__':
    main()
