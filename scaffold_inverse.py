#!/usr/bin/env python3
"""Exact inverse three-cover tests for the limited structured scaffold batch."""
import json,math,time,sys
from pathlib import Path
from sat_four_inverse import candidates,cover3
from verify import verify,prime_divisors

def certify_source(row):
 w=row['word'];p=len(w);assert row['period']==p
 full=(1<<p)-1;z=int(''.join('1' if b=='0' else '0' for b in reversed(w)),2)
 rot=lambda d:((z<<d)|(z>>(p-d)))&full
 union=z
 for a in row['source_moves']:
  a%=p;m=rot(a);assert not(z&m),(row['id'],'independence',a);union|=m
 assert union==full,(row['id'],'coverage')
 for q in prime_divisors(p):assert rot(p//q)!=z,(row['id'],'nonprimitive')
 return z

def main():
 records=[];hits=0
 input_path=sys.argv[1] if len(sys.argv)>1 else 'results/scaffold_cycles.jsonl'
 output_path=sys.argv[2] if len(sys.argv)>2 else 'results/scaffold_inverse.jsonl'
 with open(output_path,'w') as out:
  for line in open(input_path):
   row=json.loads(line);start=time.monotonic();certify_source(row);w=bytearray(map(int,row['word']));p=len(w);C=math.isqrt(p)
   D,cov,U,Z=candidates(w,C);B=cover3(D,cov,U)
   rec={'id':row['id'],'source_moves':row['source_moves'],'period':p,'max_inverse_move':C,'allowed':D,'allowed_count':len(D),'status':'no_coprime_three_cover' if B is None else 'COUNTEREXAMPLE'}
   if B is not None:
    dat={'moves':B,'period':p,'word':row['word']};v=verify(dat);assert v['counterexample'];path=Path(f'results/scaffold_hit_{row["id"]}.json');path.write_text(json.dumps(dat)+'\n');rec['certificate']=str(path);rec['verification']=v;hits+=1
   rec['seconds']=time.monotonic()-start;out.write(json.dumps(rec)+'\n');out.flush();records.append(rec)
   print(json.dumps({k:v for k,v in rec.items() if k not in ['allowed','verification']}),flush=True)
 print('DONE sources',len(records),'counterexamples',hits,flush=True)
if __name__=='__main__':main()
