#!/usr/bin/env python3
"""Check the eight printed exceptional seeds; Python standard library only."""
import json
from pathlib import Path
rows=[([11,16,20], '01'*2+'1'*4+'0'+'1'*2,61),
      ([3,11,21], '00'+'1'+'0'+'11'+'0',61),
      ([7,17,23], '010'*2+'0'+'11',73),
      ([10,21,23], '00'+'1'+'0'+'1'*4,78),
      ([5,11,24], '0'+'11'+'000'+'11'+'010',65),
      ([11,16,25], '0'+'11'+'01'+'00'+'1111',56),
      ([16,21,25], '00'+('10'+'111')*2+'0'+'11',61),
      ([13,23,25], '00'+'11'+'01'+'00'+'11111',83)]
results=[]
for A,short,expected in rows:
 c=A[2];s='1'*(c-len(short))+short;v=list(map(int,s));seen={tuple(v):0};t=0
 while True:
  v.append(1-(v[-A[0]]&v[-A[1]]&v[-A[2]]));v=v[-c:];t+=1;key=tuple(v)
  if key in seen:p=t-seen[key];break
  seen[key]=t
 assert p==expected,(A,short,p,expected)
 results.append({'moves':A,'short_seed':short,'full_seed':s,'expected_period':expected,'observed_exact_period':p})
Path('results/perturb_exception_seed_audit.json').write_text(json.dumps(results,indent=2)+'\n')
print('All eight exact printed seed periods verified.')
