#!/usr/bin/env python3
"""Extract exact four-incompatible-witness certificates for full-shift exclusions."""
import json,random
from pathlib import Path
rows={r['id']:r for r in map(json.loads,open('results/scaffold_cycles.jsonl'))}
results=[]
for rec in map(json.loads,open('results/scaffold_full.jsonl')):
 row=rows[rec['id']];w=row['word'];p=len(w);full=(1<<p)-1
 Z=int(''.join('1' if v=='0' else '0' for v in reversed(w)),2);U=full^Z
 rot=lambda d:((Z<<d)|(Z>>(p-d)))&full
 D=rec['full_allowed'];cov=[rot(d) for d in D];original=[rot(d) for d in row['source_moves']]
 groups=[]
 for i in range(4):
  others=0
  for j in range(4):
   if j!=i:others|=original[j]
  unique=original[i]&~others;choices={}
  for _ in range(96):
   if not unique:break
   bit=unique&-unique;pos=bit.bit_length()-1;unique-=bit
   mask=sum(1<<j for j,c in enumerate(cov) if (c>>pos)&1)
   choices.setdefault(mask,pos)
  groups.append(list(choices.items()))
 groups.sort(key=len)
 def choose(i,used,answer):
  if i==4:return answer
  for mask,pos in groups[i]:
   if not(mask&used):
    found=choose(i+1,used|mask,answer+[(mask,pos)])
    if found:return found
  return None
 chosen=choose(0,0,[])
 out={'id':rec['id'],'period':p,'allowed':D,'witness_found':chosen is not None}
 if chosen:
  forbidden=full^sum(1<<d for d in D);bad=0;generators=[];zs=[i for i,v in enumerate(w) if v=='0'];random.Random(0).shuffle(zs)
  for j in zs:
   bad|=((Z>>j)|(Z<<(p-j)))&full;generators.append(j)
   if bad==forbidden:break
  assert bad==forbidden
  out['difference_generators']=generators
  out['witnesses']=[{'position':pos,'allowed_predecessors':[d for j,d in enumerate(D) if (mask>>j)&1]} for mask,pos in chosen]
 results.append(out)
Path('results/scaffold_obstructions.json').write_text(json.dumps(results,indent=2)+'\n')
print('Four-disjoint-witness certificates',sum(r['witness_found'] for r in results),'of',len(results))
