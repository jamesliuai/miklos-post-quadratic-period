#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>
using namespace std;
struct Clause {array<int,4>v;int n,sign,count=0,weight=1;};
struct Occ {int c,sign;};
struct Walk {
 int p,primN;array<int,3>A;vector<int>x,bestx;vector<Clause>cl;vector<vector<Occ>>occ;vector<int>bad,pos,shifts,mismatch,pweight,quota;mt19937_64 rng;
 Walk(array<int,3>a,string w,int seed):p(w.size()),A(a),x(p),occ(p),rng(seed){
  for(int i=0;i<p;i++)x[i]=w[i]=='0';
  for(int i=0;i<p;i++){
   for(int d:A)add({i,(i+p-d)%p,0,0},2,-1);
   add({i,(i+p-A[0])%p,(i+p-A[1])%p,(i+p-A[2])%p},4,1);
  }
  int r=p;for(int q=2;q<=r;q++)if(r%q==0){shifts.push_back(p/q);while(r%q==0)r/=q;}
  primN=shifts.size();for(int d:{A[0]+A[1],A[0]+A[2],A[1]+A[2]})if(find(shifts.begin(),shifts.end(),d)==shifts.end())shifts.push_back(d);quota.resize(shifts.size(),max(8,p/100));mismatch.resize(shifts.size());pweight.resize(shifts.size(),3);pos.assign(cl.size()+shifts.size(),-1);
  for(int i=0;i<(int)cl.size();i++){for(int j=0;j<cl[i].n;j++)cl[i].count+=truth(x[cl[i].v[j]],cl[i].sign);if(!cl[i].count)badadd(i);}
  for(int k=0;k<(int)shifts.size();k++){for(int i=0;i<p;i++)mismatch[k]+=x[i]!=x[(i+shifts[k])%p];if(mismatch[k]<quota[k])badadd(cl.size()+k);}
 }
 int truth(int v,int sign){return sign==1?v:!v;}
 void add(array<int,4>v,int n,int sign){int c=cl.size();cl.push_back({v,n,sign});for(int j=0;j<n;j++)occ[v[j]].push_back({c,sign});}
 void badadd(int c){if(pos[c]!=-1)return;pos[c]=bad.size();bad.push_back(c);}
 void baddel(int c){if(pos[c]==-1)return;int k=pos[c];bad[k]=bad.back();pos[bad[k]]=k;bad.pop_back();pos[c]=-1;}
 int primdelta(int v,int k){int d=shifts[k],u=(v+d)%p,t=(v+p-d)%p;return (x[v]==x[u]?1:-1)+(x[t]==x[v]?1:-1);}
 int score(int v){int s=0;for(auto o:occ[v]){auto&c=cl[o.c];bool was=truth(x[v],o.sign);if(was&&c.count==1)s+=c.weight;if(!was&&c.count==0)s-=c.weight;}for(int k=0;k<(int)shifts.size();k++){int nd=mismatch[k]+primdelta(v,k);s+=pweight[k]*(max(0,quota[k]-nd)-max(0,quota[k]-mismatch[k]));}return s;}
 void flip(int v){
  for(auto o:occ[v]){auto&c=cl[o.c];int before=c.count;c.count+=truth(x[v],o.sign)?-1:1;if(before==0&&c.count)baddel(o.c);if(before&&c.count==0)badadd(o.c);}
  for(int k=0;k<(int)shifts.size();k++){int before=mismatch[k];mismatch[k]+=primdelta(v,k);if(before<quota[k]&&mismatch[k]>=quota[k])baddel(cl.size()+k);if(before>=quota[k]&&mismatch[k]<quota[k])badadd(cl.size()+k);}
  x[v]^=1;
 }
 int run(int steps,int &best,int &initial){initial=best=bad.size();bestx=x;int since=0;for(int it=0;it<steps;it++){
   if(bad.size()<=shifts.size()){bool ok=true;for(int c:bad)if(c<(int)cl.size())ok=false;for(int k=0;k<primN;k++)if(!mismatch[k])ok=false;if(ok)return it;}
   int b=bad[rng()%bad.size()];vector<int>cand;
   if(b<(int)cl.size()){auto&c=cl[b];for(int j=0;j<c.n;j++)cand.push_back(c.v[j]);}else for(int j=0;j<16;j++)cand.push_back(rng()%p);
   int sel=-1,low=1000000000,ties=0;
   if(rng()%100<18)sel=cand[rng()%cand.size()];else for(int v:cand){int s=score(v);if(s<low){low=s;sel=v;ties=1;}else if(s==low&&rng()%(++ties)==0)sel=v;}
   flip(sel);if((int)bad.size()<best){best=bad.size();bestx=x;since=0;}else since++;
   if(since>1000){for(int c:bad){if(c<(int)cl.size())cl[c].weight++;else pweight[c-cl.size()]++;}since=0;if(rng()%10==0)for(auto&c:cl)c.weight=max(1,c.weight/2);}
  }return -1;}
 string word(){string w;for(int v:x)w+=v?'0':'1';return w;}
 string bestword(){string w;for(int v:bestx)w+=v?'0':'1';return w;}
};
int main(int argc,char**argv){if(argc<4){cerr<<"cases_file steps output_prefix\n";return 2;}ifstream in(argv[1]);int steps=atoi(argv[2]);string prefix=argv[3],w;array<int,3>A;int idx=0;ofstream log(prefix+".jsonl");while(in>>A[0]>>A[1]>>A[2]>>w){Walk s(A,w,20261128+idx);int best,initial;int it=s.run(steps,best,initial);log<<"{\"case\":"<<idx<<",\"moves\":["<<A[0]<<","<<A[1]<<","<<A[2]<<"],\"period\":"<<w.size()<<",\"initial_bad\":"<<initial<<",\"best_bad\":"<<best<<",\"steps\":"<<(it<0?steps:it)<<",\"solved\":"<<(it>=0?"true":"false")<<"}\n";log.flush();if(best<=5){ofstream near(prefix+"_near_"+to_string(idx)+".json");near<<"{\"moves\":["<<A[0]<<","<<A[1]<<","<<A[2]<<"],\"period\":"<<w.size()<<",\"word\":\""<<s.bestword()<<"\"}\n";}if(it>=0){ofstream hit(prefix+"_hit_"+to_string(idx)+".json");hit<<"{\"moves\":["<<A[0]<<","<<A[1]<<","<<A[2]<<"],\"period\":"<<w.size()<<",\"word\":\""<<s.word()<<"\"}\n";cout<<"HIT "<<idx<<" "<<A[0]<<","<<A[1]<<","<<A[2]<<" p="<<w.size()<<endl;}if(idx%10==0)cout<<"case="<<idx<<" initial="<<initial<<" best="<<best<<" p="<<w.size()<<endl;idx++;}cout<<"DONE cases="<<idx<<endl;}
