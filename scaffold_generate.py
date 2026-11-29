#!/usr/bin/env python3
"""Small deterministic structured four-move scaffold batch, not exhaustive search."""
import itertools,json,math,random
from pathlib import Path
from additive_sharpness import candidate
R=random.Random(202611280401)
rows=[]
def emit(A,seed,meta,skip=False):
 A=sorted(set(A));
 if len(A)!=4 or math.gcd(*A)!=1:return
 c=max(A);seed=([1]*max(0,c-len(seed))+seed)[-c:]
 rows.append({'moves':A,'seed':''.join(map(str,seed)),'metadata':meta,'skip_known':skip})
def lane_history(b,k,phase):
 c=b+1;s=[1]*(c-4*k)+[0,1,1,1]*k
 for _ in range(phase):s.append(1-(s[-1]&s[-b]&s[-c]))
 return s[-c:]
def interleave(lanes):return [v for row in zip(*lanes) for v in row]
for g in range(2,9):
 for extra in [0,2,6]:
  b=4*g-1+extra;B=[g,g*b,g*(b+1)];qset={1,g-1,g+1,2*g-1,2*g+1,g*b-1,g*b+1,g*(b+1)-1,g*(b+1)+1,(g*b)//2-1,(g*b)//2+1}
  for mode in range(3):
   lanes=[lane_history(b,i,0 if mode==0 else R.randrange(2*(i+1)*b+1)) for i in range(g)]
   seed=interleave(lanes)
   if mode==2:
    for _ in range(g):seed[R.randrange(len(seed))]^=1
   for q in sorted(qset):
    if q>0 and math.gcd(q,g)==1:emit(B+[q],seed,{'family':'theorem23_added','g':g,'b':b,'q':q,'mode':mode})
def pure_base(A):
 c=max(A);s=[1]*c;seen={tuple(s):0};bits=[]
 for t in range(100000):
  v=1-(s[-A[0]]&s[-A[1]]&s[-A[2]]);s=s[1:]+[v];bits.append(v)
  old=seen.get(tuple(s))
  if old is not None:return bits[old:]
  seen[tuple(s)]=t+1
 raise RuntimeError(A)
for t in range(1,13):
 dat=candidate(t);A=dat['moves'];sharp=list(map(int,dat['word']));default=pure_base(A);c=A[-1]
 for g in [2,3,4]:
  B=[g*x for x in A];qset={1,g-1,g+1,B[0]-1,B[0]+1,B[1]-1,B[1]+1,B[2]-1,B[2]+1,(B[0]+B[1])//2-1}
  for mode in range(3):
   lanes=[]
   for j in range(g):
    w=sharp if j%2==0 else default;phase=0 if mode==0 else R.randrange(len(w));lanes.append([w[(phase+i)%len(w)] for i in range(-c,0)])
   seed=interleave(lanes)
   if mode==2:seed[R.randrange(len(seed))]^=1
   for q in sorted(qset):
    if q>0 and math.gcd(q,g)==1:emit(B+[q],seed,{'family':'sharp_clock_added','t':t,'g':g,'q':q,'mode':mode})
for family in ['flammenkamp','althofer']:
 for t in range(2,13):
  A=[2*t,5*t,6*t+1,8*t+1] if family=='flammenkamp' else [t,4*t,12*t+1,16*t+1];c=max(A)
  emit(A,[1]*c,{'family':family,'t':t,'mode':'known_default'},True)
  for mode in range(12):
   if mode<4:
    block=1+mode;seed=[int((i//block)%3!=0) for i in range(c)]
   elif mode<8:
    prob=[.5,.65,.8,.9][mode-4];seed=[int(R.random()<prob) for _ in range(c)]
   else:
    seed=[1]*c
    for _ in range((mode-7)*t):seed[R.randrange(c)]=0
   emit(A,seed,{'family':family,'t':t,'mode':mode})
Path('results/scaffold_inputs.jsonl').write_text(''.join(json.dumps({'id':i,**row})+'\n' for i,row in enumerate(rows)))
Path('results/scaffold_inputs.txt').write_text(''.join(str(i)+' '+' '.join(map(str,row['moves']))+' '+str(int(row['skip_known']))+' '+row['seed']+'\n' for i,row in enumerate(rows)))
print(len(rows),'structured four-move candidates')
