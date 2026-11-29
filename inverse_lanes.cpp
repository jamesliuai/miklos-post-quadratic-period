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
 int trials=argc>1?stoi(argv[1]):500;mt19937_64 R(123921);ofstream out("results/inverse_lanes.jsonl");long long pairs=0,compatible=0;
 for(int b=27;b<=125;b+=2){int c=b+1;U mask=(U(1)<<c)-1;
 auto next=[&](U s){return ((s<<1)|U(1-((s&1)&((s>>(b-1))&1)&((s>>b)&1))))&mask;};
 map<string,Cycle> cycles;set<int> periods;
 for(int trial=0;trial<trials;trial++){
 U s=(U(R())<<64|R())&mask,save=s;int power=1,p=0;bool found=false;
 for(int t=0;t<100000;t++){s=next(s);p++;if(s==save){found=true;break;}if(p==power){save=s;power*=2;p=0;}}
 if(!found)continue;
 string w;for(int i=0;i<p;i++){s=next(s);w+=char('0'+int(s&1));}
 // Canonicalize by minimal rotation (Booth).
 string doubled=w+w;int i=0,j=1,k=0;while(i<p&&j<p&&k<p){char a=doubled[i+k],z=doubled[j+k];if(a==z){k++;continue;}if(a>z){i+=k+1;if(i==j)i++;}else{j+=k+1;if(i==j)j++;}k=0;}
 w=doubled.substr(min(i,j),p);cycles.emplace(w,Cycle{p,w});periods.insert(p);
 }
 vector<Cycle> v;for(auto&[_,cy]:cycles)v.push_back(cy);
 long long filtered=0;
 for(int x=0;x<(int)v.size();x++)for(int y=x+1;y<(int)v.size();y++){
 auto &X=v[x],&Y=v[y];int d=gcd(X.p,Y.p);long long P=2LL*(X.p/d)*Y.p;if(P<4LL*c*c||d==1)continue;filtered++;pairs++;
 vector<int> zx(d),zy(d);for(int i=0;i<X.p;i++)if(X.w[i]=='0')zx[i%d]=1;for(int j=0;j<Y.p;j++)if(Y.w[j]=='0')zy[j%d]=1;
 vector<int> safe;for(int k=0;k<d;k++){bool ok=true;for(int i=0;i<d;i++)if(zx[i]&&zy[(i+k)%d]){ok=false;break;}if(ok)safe.push_back(k);}
 if(safe.empty())continue;compatible++;cout<<"COMPAT b="<<b<<" p="<<X.p<<","<<Y.p<<" d="<<d<<" P="<<P<<" safe=";for(int k:safe)cout<<k<<",";cout<<endl;
 out<<"{\"b\":"<<b<<",\"p0\":"<<X.p<<",\"p1\":"<<Y.p<<",\"w0\":\""<<X.w<<"\",\"w1\":\""<<Y.w<<"\",\"safe\":[";for(int i=0;i<(int)safe.size();i++)out<<(i?",":"")<<safe[i];out<<"]}\n";out.flush();
 }
 cout<<"b="<<b<<" cycles="<<v.size()<<" periods="<<periods.size()<<" candidate_pairs="<<filtered<<" cumulative="<<pairs<<" compatible="<<compatible<<endl;
 }
}
