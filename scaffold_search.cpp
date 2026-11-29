#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;using U=uint64_t;
struct Cycle{long long period=0,steps=0;string word;};
Cycle run(array<int,4>A,string seed,long long cap){
 int c=A[3],pos=0;vector<unsigned char>s,save;for(char v:seed)s.push_back(v-'0');save=s;
 U h=0,mult=1,base=1000000007ULL;for(int i=0;i<c;i++){h=h*base+s[i];if(i<c-1)mult*=base;}U check=h;long long power=1,lam=0;
 for(long long t=1;t<=cap;t++){
  int v=1;for(int a:A){int j=pos+c-a;if(j>=c)j-=c;v&=s[j];}v=1-v;
  h=(h-s[pos]*mult)*base+v;s[pos]=v;if(++pos==c)pos=0;lam++;
  if(h==check){bool eq=true;for(int j=0;j<c;j++)if(s[(pos+j)%c]!=save[j]){eq=false;break;}if(eq){
   Cycle r;r.period=lam;r.steps=t;
   if(lam<1LL*c*c)return r;
   vector<unsigned char>w=save;for(long long j=0;j<lam;j++){int v=1;for(int a:A)v&=w[w.size()-a];w.push_back(1-v);r.word+=char('0'+1-v);}
   return r;
  }}
  if(lam==power){for(int j=0;j<c;j++)save[j]=s[(pos+j)%c];check=h;power*=2;lam=0;}
 }return{0,cap,""};
}
string canon(const string&w){int n=w.size(),i=0,j=1,k=0;while(i<n&&j<n&&k<n){char a=w[(i+k)%n],b=w[(j+k)%n];if(a==b){k++;continue;}if(a>b){i+=k+1;if(i==j)i++;}else{j+=k+1;if(i==j)j++;}k=0;}int q=min(i,j);return w.substr(q)+w.substr(0,q);}
int main(int argc,char**argv){long long cap=argc>1?stoll(argv[1]):1000000;string input=argc>2?argv[2]:"results/scaffold_inputs.txt",prefix=argc>3?argv[3]:"results/scaffold";ifstream in(input);ofstream results(prefix+"_cycles.jsonl"),stats(prefix+"_stats.jsonl");int id,skip;array<int,4>A;string seed;set<string>seen;long long total=0,cut=0,high=0,dense=0,duplicate=0;double best=0;
 while(in>>id>>A[0]>>A[1]>>A[2]>>A[3]>>skip>>seed){auto r=run(A,seed,cap);total++;if(!r.period)cut++;long long zeros=count(r.word.begin(),r.word.end(),'0');string status="short";
 if(r.period>=1LL*A[3]*A[3]){high++;if(4*zeros<r.period)status="density_impossible";else{dense++;string w=canon(r.word);bool fresh=seen.insert(w).second;if(skip)status="known_default";else if(!fresh){status="duplicate";duplicate++;}else{status="inverse_candidate";results<<"{\"id\":"<<id<<",\"source_moves\":["<<A[0]<<","<<A[1]<<","<<A[2]<<","<<A[3]<<"],\"period\":"<<r.period<<",\"word\":\""<<w<<"\"}\n";results.flush();}}}
 if(!r.period)status="cutoff";
 double ratio=double(r.period)/(A[3]*A[3]);if(ratio>best){best=ratio;cout<<"BEST id="<<id<<" A="<<A[0]<<","<<A[1]<<","<<A[2]<<","<<A[3]<<" p="<<r.period<<" ratio="<<ratio<<" status="<<status<<endl;}
 stats<<"{\"id\":"<<id<<",\"period\":"<<r.period<<",\"steps\":"<<r.steps<<",\"zeros\":"<<zeros<<",\"status\":\""<<status<<"\"}\n";
 if(total%250==0)cout<<"PROGRESS "<<total<<" cutoff="<<cut<<" high="<<high<<" dense="<<dense<<" duplicate="<<duplicate<<endl;
 }
 cout<<"DONE total="<<total<<" cutoff="<<cut<<" high="<<high<<" dense="<<dense<<" duplicate="<<duplicate<<endl;
}
