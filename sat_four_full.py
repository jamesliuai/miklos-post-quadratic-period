#!/usr/bin/env python3
import json,math,time,argparse,random,numpy as np
from sat_four_inverse import cycle
from sat_compress import compress

def full(w):
 p=len(w);full=(1<<p)-1;z=int(''.join('1' if b==0 else '0' for b in reversed(w)),2)
 a=1-np.frombuffer(w,dtype=np.uint8).astype(np.float64);f=np.fft.rfft(a);corr=np.fft.irfft(f*f.conj(),n=p)
 D=np.flatnonzero(corr<.5).tolist();covers=[]
 for d in D:
  m=((z<<d)|(z>>(p-d)))&full
  assert not(z&m),('FFT false positive',d)
  covers.append(m)
 # Certify that FFT omitted no admissible shift: Z-Z is exactly the
 # forbidden-shift set. Every accepted shift was checked above.
 target=full ^ sum(1<<d for d in D);bad=0
 zs=[i for i,v in enumerate(w) if not v];random.Random(0).shuffle(zs)
 for count,j in enumerate(zs,1):
  bad |= ((z>>j)|(z<<(p-j)))&full
  if bad==target:break
 assert bad==target, 'FFT missed a zero correlation'
 return D,covers,full^z,float(np.max(np.abs(corr-np.rint(corr))))

def triples(D,covers,U):
 cache={};hits=[]
 for i in range(len(D)):
  for j in range(i+1,len(D)):
   missing=U&~(covers[i]|covers[j])
   if not missing:ks=range(j+1,len(D))
   else:
    pos=(missing&-missing).bit_length()-1
    if pos not in cache:cache[pos]=[k for k,m in enumerate(covers) if (m>>pos)&1]
    ks=cache[pos]
   for k in ks:
    if k<=j:continue
    if not(missing&~covers[k]):hits.append([D[i],D[j],D[k]])
 return hits

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--max-t',type=int,default=20);args=ap.parse_args()
 with open('results/sat_four_full.jsonl','w') as f:
  for family in ['flammenkamp','althofer']:
   for t in range(1,args.max_t+1):
    A=[2*t,5*t,6*t+1,8*t+1] if family=='flammenkamp' else [t,4*t,12*t+1,16*t+1]
    start=time.monotonic();w,mu=cycle(A);p=len(w)
    if 4*w.count(0)<p:continue
    D,covs,U,err=full(w);ts=triples(D,covs,U);rec={'family':family,'t':t,'period':p,'full_allowed_count':len(D),'full_allowed':D,'three_covers':ts,'fft_rounding_error':err}
    if ts:
     best=None
     for B in ts:
      if math.gcd(*B,p)!=1:continue
      r=compress(B,p)
      if best is None or r['max']<best['max']:best=r
     rec['best']=best
     if best and best['ratio']>=1 and math.gcd(*best['moves'])==1:
      u=best['multiplier'];inv=pow(u,-1,p);v=''.join(str(w[(inv*i)%p]) for i in range(p));path=f'results/sat_four_full_hit_{family}_{t}.json';json.dump({'moves':best['moves'],'period':p,'word':v},open(path,'w'));rec['certificate']=path
    rec['seconds']=time.monotonic()-start;f.write(json.dumps(rec)+'\n');f.flush();print(json.dumps({k:v for k,v in rec.items() if k not in ['full_allowed','three_covers']}),'three_covers',len(ts),flush=True)
if __name__=='__main__':main()
