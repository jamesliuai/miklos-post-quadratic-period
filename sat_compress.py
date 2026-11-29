#!/usr/bin/env python3
"""Exact unit-multiplier minimization of the largest positive move modulo p.

For a primitive cyclic solution of period p, z[j]=w[u^{-1}j mod p]
solves the recurrence with moves u*A modulo p whenever gcd(u,p)=1.
The search enumerates all multipliers capable of improving the known maximum,
by solving one congruence. It does not sample multipliers.
"""
import glob,json,math,argparse

def compress(A,p):
 A=tuple(sorted(A));best=max(A);bestmoves=A;bestu=1
 anchor=min(A,key=lambda a:math.gcd(a,p));g=math.gcd(anchor,p);m=p//g
 inv=pow(anchor//g,-1,m)
 tested=0
 for r in range(g,best+1,g):
  if r>best:break
  u0=(r//g*inv)%m
  for k in range(g):
   u=u0+k*m
   if math.gcd(u,p)!=1:continue
   moves=tuple(sorted((u*a)%p for a in A));tested+=1
   if moves[0]==0 or len(set(moves))<3:continue
   h=math.gcd(*moves)
   if h>1 and math.gcd(h,p)==1:
    moves=tuple(a//h for a in moves);u=u*pow(h,-1,p)%p
   if max(moves)<best:best=max(moves);bestmoves=moves;bestu=u
 return {'source_moves':A,'period':p,'moves':bestmoves,'multiplier':bestu,'max':best,'ratio':p/best**2,'tested':tested}

def main():
 ap=argparse.ArgumentParser();ap.add_argument('paths',nargs='*');args=ap.parse_args();paths=args.paths or glob.glob('results/perturb*.jsonl')
 seen=set();records=[]
 for path in paths:
  for lineno,line in enumerate(open(path),1):
   try:d=json.loads(line)
   except json.JSONDecodeError:continue
   if not all(k in d for k in ('a','b','c','period')) or d['period']<=0:continue
   A=tuple(d[k] for k in ('a','b','c'));p=d['period']
   if (A,p) in seen:continue
   seen.add((A,p));r=compress(A,p);r.update(source=path,line=lineno,seed=d.get('seed'));records.append(r)
   if r['ratio']>=1 and math.gcd(*r['moves'])==1:
    print('CANDIDATE',json.dumps({k:v for k,v in r.items() if k!='seed'}),flush=True)
 with open('results/sat_compress.jsonl','w') as f:
  for r in records:f.write(json.dumps(r)+'\n')
 print('count',len(records),'tested',sum(r['tested'] for r in records),'best')
 for r in sorted(records,key=lambda r:r['ratio'],reverse=True)[:10]:print(json.dumps({k:v for k,v in r.items() if k!='seed'}))
if __name__=='__main__':main()
