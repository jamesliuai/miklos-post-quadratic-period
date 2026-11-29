#!/usr/bin/env python3
import json
from pathlib import Path
rows=list(map(json.loads,open('results/perturb_multiples.jsonl')))
# Add a few audited additive controls; all other records are the saved nonadditive cycles.
rows+=list(map(json.loads,open('results/perturb_evolve.jsonl')))[-12:]
for r in json.load(open('results/perturb_exception_seed_audit.json')):
 A=r['moves'];seed=list(map(int,r['full_seed']));p=r['expected_period'];c=A[-1]
 # The printed seeds may include a transient. Obtain an actual recurring state.
 seen={tuple(seed):0};s=seed.copy()
 while True:
  s=s[1:]+[1-(s[-A[0]]&s[-A[1]]&s[-A[2]])]
  if tuple(s) in seen:break
  seen[tuple(s)]=len(seen)
 rows.append({'a':A[0],'b':A[1],'c':A[2],'period':p,'seed':''.join(map(str,s))})
Path('results/scaffold_snake_inputs.txt').write_text(''.join(f"{i} {r['a']} {r['b']} {r['c']} {r['period']} {r['seed']}\n" for i,r in enumerate(rows)))
Path('results/scaffold_snake_metadata.json').write_text(json.dumps([{'id':i,'moves':[r['a'],r['b'],r['c']],'period':r['period']} for i,r in enumerate(rows)])+'\n')
print(len(rows),'exact saved cycles prepared')
