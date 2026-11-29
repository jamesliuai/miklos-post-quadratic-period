#!/usr/bin/env python3
"""Verify full-shift impossibility certificates using only exact integer arithmetic."""
import json
from scaffold_inverse import certify_source
rows={r['id']:r for r in map(json.loads,open('results/scaffold_cycles.jsonl'))}
count=0
for rec in json.load(open('results/scaffold_obstructions.json')):
 if not rec['witness_found']:continue
 row=rows[rec['id']];z=certify_source(row);w=row['word'];p=len(w);full=(1<<p)-1;D=rec['allowed'];assert len(D)==len(set(D));allowed=0
 for d in D:
  assert 0<d<p
  assert not(z&(((z<<d)|(z>>(p-d)))&full))
  allowed|=1<<d
 forbidden=0
 for j in rec['difference_generators']:
  assert w[j]=='0'
  forbidden|=((z>>j)|(z<<(p-j)))&full
 assert forbidden==(full^allowed)
 used=set();assert len(rec['witnesses'])==4
 for witness in rec['witnesses']:
  i=witness['position'];assert w[i]=='1'
  neighborhood={d for d in D if w[(i-d)%p]=='0'}
  assert neighborhood==set(witness['allowed_predecessors'])
  assert neighborhood and not(used&neighborhood)
  used|=neighborhood
 count+=1
print('Verified',count,'full-residue obstructions: each word needs at least four moves.')
