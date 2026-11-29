#!/usr/bin/env python3
"""Search three-move realizations of exact four-move periodic words."""
import argparse,math,itertools,json,time

def cycle(A,limit=2000000):
 c=max(A);mask=(1<<c)-1;st=mask;seen={st:0};bits=bytearray()
 for t in range(limit):
  v=1
  for a in A:v &= (st>>(a-1))&1
  w=1-v;bits.append(w);st=((st<<1)|w)&mask
  old=seen.get(st)
  if old is not None:return bits[old:],old
  seen[st]=t+1
 return None,None

def candidates(w,C):
 p=len(w);full=(1<<p)-1;z=int(''.join('1' if b==0 else '0' for b in reversed(w)),2)
 D=[];cover=[]
 for a in range(1,C+1):
  m=((z<<a)|(z>>(p-a)))&full
  if not(z&m):D.append(a);cover.append(m)
 return D,cover,full^z,z

def cover3(D,cover,universe):
 for i in range(len(D)):
  for j in range(i+1,len(D)):
   missing=universe&~(cover[i]|cover[j])
   if not missing:
    for k in range(j+1,len(D)):
     if math.gcd(D[i],D[j],D[k])==1:return [D[i],D[j],D[k]]
   witness=missing&-missing
   for k in range(j+1,len(D)):
    if witness&cover[k] and not(missing&~cover[k]) and math.gcd(D[i],D[j],D[k])==1:return [D[i],D[j],D[k]]
 return None

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--max-t',type=int,default=30);ap.add_argument('--limit',type=int,default=2000000);args=ap.parse_args()
 with open('results/sat_four_inverse.jsonl','w') as out:
  for family in ['flammenkamp','althofer']:
   for t in range(1,args.max_t+1):
    A=[2*t,5*t,6*t+1,8*t+1] if family=='flammenkamp' else [t,4*t,12*t+1,16*t+1]
    start=time.monotonic();w,mu=cycle(A,args.limit)
    if w is None:print(family,t,'CUTOFF',flush=True);continue
    p=len(w);z=w.count(0);d={'family':family,'t':t,'source_moves':A,'period':p,'preperiod':mu,'zeros':z,'density':z/p}
    if 4*z<p:d['status']='density_impossible'
    else:
     C=math.isqrt(p);D,cov,U,Z=candidates(w,C);d.update(allowed=D,allowed_count=len(D),max=C);B=cover3(D,cov,U);d['status']='no_triple' if B is None else 'CANDIDATE'
     if B is not None:
      d['moves']=B;path=f'results/sat_four_hit_{family}_{t}.json';json.dump({'moves':B,'period':p,'word':''.join(map(str,w))},open(path,'w'));d['certificate']=path
    d['seconds']=time.monotonic()-start;out.write(json.dumps(d)+'\n');out.flush();print(json.dumps(d),flush=True)
if __name__=='__main__':main()
