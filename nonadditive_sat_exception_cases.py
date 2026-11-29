import math,json

def cycle(A,seed):
 c=max(A);s=[1]*(c-len(seed))+list(map(int,seed));st=0
 for v in s:st=st*2+v
 seen={st:0};out=[];mask=(1<<c)-1
 while True:
  v=1-math.prod((st>>(a-1))&1 for a in A);out.append(v);st=((st<<1)|v)&mask
  if st in seen:return out[seen[st]:]
  seen[st]=len(out)

bases=[([11,16,20],'01011111011',61),([3,11,21],'0010110',61),([7,17,23],'010010011',73),([10,21,23],'00101111',78),([5,11,24],'01100011010',65),([11,16,25],'01101001111',56),([16,21,25],'001011110111011',61),([13,23,25],'0011010011111',83)]
cases=[]
for A,seed,p in bases:
 L0=cycle(A,'');L1=cycle(A,seed);assert len(L1)==p,(A,len(L1),p)
 P=2*math.lcm(len(L0),len(L1));print(A,len(L0),len(L1),'interleave',P)
 if P<(2*A[2]+1)**2:continue
 w=''.join(str((L0,L1)[i%2][(i//2)%len((L0,L1)[i%2])]) for i in range(P))
 assert all(int(w[i])==1-math.prod(int(w[(i-2*a)%P]) for a in A) for i in range(P))
 for j in range(3):
  for off in [-1,1]:
   B=[2*a for a in A];B[j]+=off
   if B[0]+B[1]==B[2]:continue
   for dp in [-2,-1,0,1,2]:cases.append((B,(w+w)[:P+dp]))
with open('results/nonadditive_sat_exception_cases.txt','w') as f:
 for A,w in cases:f.write(' '.join(map(str,A))+' '+w+'\n')
print('cases',len(cases))
