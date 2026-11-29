import math,json
from pathlib import Path

def lane(b,k):
 A=[1,b,b+1];c=b+1;seed=[1]*c
 for j in range(k):seed[c-4*k+4*j]=0
 st=0
 for v in seed:st=(st<<1)|v
 seen={st:0};out=[];mask=(1<<c)-1
 while True:
  v=1-math.prod((st>>(a-1))&1 for a in A);out.append(v);st=((st<<1)|v)&mask
  if st in seen:return out[seen[st]:]
  seen[st]=len(out)

cases=[]
for b in [13,17,21,25]:
 L0=lane(b,0);L1=lane(b,1);P=2*math.lcm(len(L0),len(L1))
 w=''.join(str((L0,L1)[i%2][(i//2)%len((L0,L1)[i%2])]) for i in range(P))
 assert all(int(w[i])==1-math.prod(int(w[(i-a)%P]) for a in [2,2*b,2*b+2]) for i in range(P))
 for A in [[2,2*b+1,2*b+2],[2,2*b,2*b+1],[3,2*b,2*b+2],[1,2*b,2*b+2],[2,2*b,2*b+3]]:
  for dp in [-2,-1,0,1,2]:
   p=P+dp;v=(w+w)[:p]
   cases.append((A,v))
with open('results/nonadditive_sat_cases.txt','w') as f:
 for A,w in cases:f.write(' '.join(map(str,A))+' '+w+'\n')
print('cases',len(cases))
