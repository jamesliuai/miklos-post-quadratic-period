#!/usr/bin/env python3
"""Unit propagation of general NOR3 structural motifs in bounded Z^3 patches."""
from collections import deque, Counter
import json
from pathlib import Path
E=((1,0,0),(0,1,0),(0,0,1))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)

def closure(radius, motif):
    values={};queue=deque();conflicts=[]
    def inside(v):return all(abs(x)<=radius for x in v)
    def put(v,x):
        if not inside(v):return
        if v in values:
            if values[v]!=x:conflicts.append((v,x))
            return
        values[v]=x;queue.append(v)
    for v,x in motif:put(v,x)
    while queue and not conflicts:
        v=queue.popleft()
        if values[v]:
            for e in E:
                put(add(v,e),0);put(add(v,neg(e)),0)
        # Clauses that can change when this variable is fixed.
        for q in [v]+[add(v,e) for e in E]:
            nodes=[q]+[add(q,neg(e)) for e in E]
            if not all(inside(w) for w in nodes):continue
            if any(values.get(w)==1 for w in nodes):continue
            missing=[w for w in nodes if w not in values]
            if not missing:conflicts.append((q,'coverage'))
            elif len(missing)==1:put(missing[0],1)
    return values,conflicts

def main():
    motifs={
      'reverse':[((0,0,0),0),((1,0,0),0),((0,1,0),0),((0,0,1),0),((-1,0,0),1)],
      'diamond':[((0,0,0),1),((2,0,0),1),((1,1,0),1),((1,-1,1),1)]}
    for name,motif in motifs.items():
        for r in [3,5,10,20,30]:
            val,conflict=closure(r,motif)
            zeros=[v for v,x in val.items() if x]
            sums=Counter(sum(v) for v in zeros)
            print(name,r,'assigned',len(val),'zeros',len(zeros),'conflict',conflict[:1],
                  'sumrange',min(sums),max(sums),flush=True)
            if r==20:
                Path('results/nonadditive_closure_'+name+'.json').write_text(json.dumps(
                    {'radius':r,'zeros':zeros,'nonzeros':[v for v,x in val.items() if not x]},indent=1)+'\n')
                print('zeros_near',sorted(v for v in zeros if sum(abs(x) for x in v)<10),flush=True)
if __name__=='__main__':main()
