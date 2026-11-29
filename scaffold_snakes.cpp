#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <tuple>
#include <vector>
using namespace std;using ll=long long;
struct DSU{vector<int>p;DSU(int n):p(n){iota(p.begin(),p.end(),0);}int find(int x){return p[x]==x?x:p[x]=find(p[x]);}void join(int x,int y){p[find(x)]=find(y);}};
int main(){ifstream in("results/scaffold_snake_inputs.txt");ofstream out("results/scaffold_snakes.jsonl");int id,a,b,c,p,count=0;string seed;ll allzeros=0;
while(in>>id>>a>>b>>c>>p>>seed){vector<int>w;for(char v:seed)w.push_back(v-'0');for(int i=0;i<p;i++)w.push_back(1-(w[w.size()-a]&w[w.size()-b]&w[w.size()-c]));for(int i=0;i<c;i++)if(w[w.size()-c+i]!=seed[i]-'0'){cerr<<"INVALID CLOSURE id="<<id<<endl;return 1;}w.erase(w.begin(),w.begin()+c);
 vector<int>Z,ix(p,-1);for(int i=0;i<p;i++)if(!w[i]){ix[i]=Z.size();Z.push_back(i);}int m=Z.size();allzeros+=m;DSU dsu(m);array<int,3>base={a+b,a+c,b+c},comp={c,b,a};array<vector<int>,3>next,delta;
 auto mod=[&](ll n){return int((n%p+p)%p);};
 for(int j=0;j<3;j++){next[j].resize(m);delta[j].resize(m);vector<int>indeg(m);for(int u=0;u<m;u++){int i=Z[u];bool first=!w[mod(i+base[j])],second=!w[mod(i+base[j]-comp[j])];if(first==second){cerr<<"NONUNIQUE "<<id<<" "<<j<<" "<<i<<endl;return 2;}int d=base[j]-(second?comp[j]:0),v=ix[mod(i+d)];next[j][u]=v;delta[j][u]=d;indeg[v]++;dsu.join(u,v);}for(int n:indeg)if(n!=1){cerr<<"NONPERM "<<id<<endl;return 3;}}
 for(int j=0;j<3;j++)for(int k=j+1;k<3;k++)for(int u=0;u<m;u++)if(delta[j][u]+delta[k][next[j][u]]!=delta[k][u]+delta[j][next[k][u]]){cerr<<"NONCOMMUTE id="<<id<<" maps="<<j<<","<<k<<" at="<<Z[u]<<endl;return 4;}
 set<int>components;for(int u=0;u<m;u++)components.insert(dsu.find(u));
 out<<"{\"id\":"<<id<<",\"moves\":["<<a<<","<<b<<","<<c<<"],\"period\":"<<p<<",\"zeros\":"<<m<<",\"components\":"<<components.size()<<",\"snakes\":[";
 for(int j=0;j<3;j++){vector<bool>done(m);map<tuple<int,ll,int>,int>types;for(int u=0;u<m;u++)if(!done[u]){int v=u,len=0,subtract=0;ll sum=0;do{done[v]=true;len++;sum+=delta[j][v];subtract+=delta[j][v]!=base[j];v=next[j][v];}while(v!=u);if(sum%p){cerr<<"WINDING NONINTEGRAL"<<endl;return 5;}types[{len,sum/p,subtract}]++;}
  if(j)out<<",";out<<"{\"base\":"<<base[j]<<",\"complement\":"<<comp[j]<<",\"types\":[";int num=0;for(auto &[data,n]:types){if(num++)out<<",";auto[L,H,K]=data;out<<"{\"length\":"<<L<<",\"winding\":"<<H<<",\"subtracted\":"<<K<<",\"cycles\":"<<n<<"}";}out<<"]}";
 }
 out<<"]}\n";if(++count%500==0)cout<<"CHECKED "<<count<<" zeros="<<allzeros<<endl;
}
cout<<"DONE cycles="<<count<<" zeros="<<allzeros<<endl;
}
