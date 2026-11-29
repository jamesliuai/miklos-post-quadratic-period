#!/usr/bin/env python3
"""Select informative scaffold words and certify inverse coverage over all shifts."""
import json,math,time
from pathlib import Path
from sat_four_full import full,triples
from sat_compress import compress
from verify import verify
rows={r['id']:r for r in map(json.loads,open('results/scaffold_cycles.jsonl'))}
inv=list(map(json.loads,open('results/scaffold_inverse.jsonl')))
ids={r['id'] for r in inv if r['allowed_count']>4}
ids|={r['id'] for r in sorted(inv,key=lambda r:r['period']/r['source_moves'][-1]**2,reverse=True)[:8]}
with open('results/scaffold_full.jsonl','w') as out:
 for id in sorted(ids):
  row=rows[id];start=time.monotonic();w=bytearray(map(int,row['word']));p=len(w);D,covs,U,err=full(w);ts=triples(D,covs,U)
  rec={'id':id,'source_moves':row['source_moves'],'period':p,'full_allowed':D,'full_allowed_count':len(D),'three_covers':ts,'fft_error':err,'status':'no_three_cover'}
  if ts:
   rec['status']='three_covers_exist';best=None
   for B in ts:
    if math.gcd(*B,p)!=1:continue
    r=compress(B,p)
    if best is None or r['max']<best['max']:best=r
   rec['best_compression']=best
   if best and best['ratio']>=1 and math.gcd(*best['moves'])==1:
    u=best['multiplier'];ui=pow(u,-1,p);v=''.join(str(w[(ui*i)%p]) for i in range(p));data={'moves':best['moves'],'period':p,'word':v};verification=verify(data);assert verification['counterexample'];path=Path(f'results/scaffold_full_hit_{id}.json');path.write_text(json.dumps(data)+'\n');rec['certificate']=str(path);rec['status']='COUNTEREXAMPLE'
  rec['seconds']=time.monotonic()-start;out.write(json.dumps(rec)+'\n');out.flush();print(json.dumps({k:v for k,v in rec.items() if k not in ['full_allowed','three_covers']}),'three_covers',len(ts),flush=True)
print('DONE',len(ids),'selected full-shift audits',flush=True)
