#!/usr/bin/env python3
"""Exact structural checks on the saved additive-cycle records; no random search."""
import json,math
from pathlib import Path

def word(row):
 a,b,c=row['a'],row['b'],row['c'];p=row['period'];v=list(map(int,row['seed']))
 for _ in range(p):v.append(1-(v[-a]&v[-b]&v[-c]))
 assert v[-c:]==list(map(int,row['seed']))
 w=v[c:]
 for i in range(p):assert w[i]==1-(w[(i-a)%p]&w[(i-b)%p]&w[(i-c)%p])
 return w

def permutation_cycles(mapping):
 unused=set(mapping);out=[]
 while unused:
  i=min(unused);cycle=[];j=i
  while j in unused:unused.remove(j);cycle.append(j);j=mapping[j]
  assert j==i
  out.append(cycle)
 return out

def analyze(row):
 a,b,c=row['a'],row['b'],row['c'];assert c==a+b
 w=word(row);p=len(w);Z=[i for i,v in enumerate(w) if not v];Zs=set(Z)
 sf={};tf={};sl={};tl={}
 for i in Z:
  sa=[i+d for d in (2*a,2*a+b) if w[(i+d)%p]==0]
  ta=[i+d for d in (2*b,2*b+a) if w[(i+d)%p]==0]
  assert len(sa)==len(ta)==1
  sl[i]=sa[0]-i;tl[i]=ta[0]-i;sf[i]=sa[0]%p;tf[i]=ta[0]%p
 assert len(set(sf.values()))==len(Z)==len(set(tf.values()))
 assert all(sl[i]+tl[sf[i]]==tl[i]+sl[tf[i]] for i in Z)
 assert all(tf[sf[i]]==sf[tf[i]] for i in Z)
 unseen=set(Z);components=[]
 while unseen:
  stack=[min(unseen)];comp=[]
  while stack:
   i=stack.pop()
   if i not in unseen:continue
   unseen.remove(i);comp.append(i);stack.extend((sf[i],tf[i]))
  components.append(comp)
 sc=permutation_cycles(sf);tc=permutation_cycles(tf)
 def cycle_data(cycles,steps,short):
  return sorted({(len(cyc),sum(steps[i] for i in cyc)//p,sum(steps[i]==short for i in cyc)) for cyc in cycles})
 start=Z[0];ss=start+sl[start];tt=start+tl[start];e=int(ss-start==2*a);d=1-e;l=int(tt-start==2*b);k=1-l
 for steps in range(10000000):
  if ss==tt:break
  if ss<tt:
   step=sl[ss%p];e+=step==2*a;d+=step!=2*a;ss+=step
  else:
   step=tl[tt%p];l+=step==2*b;k+=step!=2*b;tt+=step
 else:raise ValueError('no merge within bound')
 hnum=2*(k+l)-d;assert hnum%a==0
 h=hnum//a
 return {'moves':[a,b,c],'period':p,'zeros':len(Z),'components':len(components),'component_sizes':sorted(map(len,components)),'s_cycles':len(sc),'t_cycles':len(tc),'s_cycle_invariants':cycle_data(sc,sl,2*a),'t_cycle_invariants':cycle_data(tc,tl,2*b),'e':e,'d':d,'k':k,'l':l,'first_merge_scale':ss-start,'h':h,'period_divides_scale':(ss-start)%p==0}

if __name__=='__main__':
 rows=[json.loads(x) for x in Path('results/perturb_evolve.jsonl').read_text().splitlines()]
 results=[]
 for row in rows:
  if row['c']==row['a']+row['b']:results.append(analyze(row))
 Path('results/perturb_snakes.jsonl').write_text(''.join(json.dumps(r)+'\n' for r in results))
 best=json.loads(Path('results/perturb_best.json').read_text());w=word(best)
 Path('results/perturb_best_cycle.json').write_text(json.dumps({'moves':[best['a'],best['b'],best['c']],'period':len(w),'word':''.join(map(str,w))},indent=2)+'\n')
 print('checked',len(results),'additive cycles')
 print('component counts',sorted({r['components'] for r in results}),'h values',sorted({r['h'] for r in results}))
 print('all periods divide first merge scale:',all(r['period_divides_scale'] for r in results))
 print('best:',json.dumps(analyze(best),indent=2))
