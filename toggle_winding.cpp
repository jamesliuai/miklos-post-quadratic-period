#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <vector>
using namespace std;using U=__uint128_t;
struct Cycle{int p;string w;};
int main(int argc,char**argv){
 int trials=argc>1?stoi(argv[1]):500;mt19937_64 R(123921);ofstream out("results/toggle_winding.jsonl");long long pairs=0,compatible=0;
 for(int a:{3,5,7,11,13,17,23,29,31,37})for(int q:{1,3,5,7,9})for(int delta:{0}){int b=2*a+q,c=a+b+delta;if(c>126||b>=c||gcd(gcd(a,b),c)>1)continue;U mask=(U(1)<<c)-1;
 auto next=[&](U s){return ((s<<1)|U(1-(((s>>(a-1))&1)&((s>>(b-1))&1)&((s>>(c-1))&1))))&mask;};
 map<string,Cycle> cycles;set<int> periods;
 for(int trial=0;trial<trials;trial++){
 U s=(U(R())<<64|R())&mask,save=s;int power=1,p=0;bool found=false;
 for(int t=0;t<100000;t++){s=next(s);p++;if(s==save){found=true;break;}if(p==power){save=s;power*=2;p=0;}}
 if(!found)continue;
 string w;for(int i=0;i<p;i++){s=next(s);w+=char('0'+int(s&1));}
 // Canonicalize by minimal rotation (Booth).
 string doubled=w+w;int i=0,j=1,k=0;while(i<p&&j<p&&k<p){char a=doubled[i+k],z=doubled[j+k];if(a==z){k++;continue;}if(a>z){i+=k+1;if(i==j)i++;}else{j+=k+1;if(i==j)j++;}k=0;}
 w=doubled.substr(min(i,j),p);if(p>=c*c){cerr<<"COUNTEREXAMPLE A="<<a<<","<<b<<","<<c<<" p="<<p<<" word="<<w<<endl;return 0;}cycles.emplace(w,Cycle{p,w});periods.insert(p);
 }

 for(auto &[_,cy]:cycles){
  auto &w=cy.w;int p=cy.p,start=w.find('0');
  auto f=[&](long long i){return i+(w[(i+2*a)%p]=='0'?2*a:2*a+b);};
  auto g=[&](long long i){return i+(w[(i+2*b)%p]=='0'?2*b:2*b+a);};
  for(int i=0;i<p;i++)if(w[i]=='0'&&f(g(i))!=g(f(i))){cerr<<"NONCOMMUTE A="<<a<<","<<b<<","<<c<<" p="<<p<<" i="<<i<<endl;return 0;}
  long long ss=f(start),tt=g(start);int e=ss-start==2*a,d=1-e,l=tt-start==2*b,k=1-l;
  while(ss!=tt&&max(ss,tt)<100000000){if(ss<tt){auto v=f(ss);if(v-ss==2*a)e++;else d++;ss=v;}else{auto v=g(tt);if(v-tt==2*b)l++;else k++;tt=v;}}
  int h=(2*(l+k)-d)/a;
  if(h!=1||ss!=tt)cout<<"WINDING A="<<a<<","<<b<<","<<c<<" p="<<p<<" h="<<h<<" scale="<<ss-start<<" e,d,k,l="<<e<<","<<d<<","<<k<<","<<l<<endl;
 }
 cout<<"A="<<a<<","<<b<<","<<c<<" checked="<<cycles.size()<<endl;
 }
}
