#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
struct Result {long long p,steps;};
Result period(const array<int,3>& A,const vector<unsigned char>& seed,long long cap){
 int c=A[2];vector<unsigned char>s(seed),saved(seed);int pos=0; U h=0,base=1000000007ULL,mult=1;
 for(int i=0;i<c;i++){h=h*base+s[i];if(i<c-1)mult*=base;} U checkpoint=h;
 long long power=1,lam=0;
 for(long long t=1;t<=cap;t++){
  unsigned char v=1-(s[(pos+c-A[0])%c]&s[(pos+c-A[1])%c]&s[pos]);
  h=(h-s[pos]*mult)*base+v;s[pos]=v;if(++pos==c)pos=0;lam++;
  if(h==checkpoint){bool eq=true;for(int j=0;j<c;j++)if(s[(pos+j)%c]!=saved[j]){eq=false;break;}if(eq)return {lam,t};}
  if(lam==power){for(int j=0;j<c;j++)saved[j]=s[(pos+j)%c];checkpoint=h;power*=2;lam=0;}
 }return {0,cap};
}
vector<unsigned char> lane(int b,int k,int phase){
 int c=b+1;vector<unsigned char>x(c,1);for(int j=0;j<k;j++)x[c-4*k+4*j]=0;
 for(int t=0;t<phase;t++)x.push_back(1-(x[x.size()-1]&x[x.size()-b]&x[x.size()-c]));
 return vector<unsigned char>(x.end()-c,x.end());
}
vector<unsigned char> make_seed(int n,int b,int c,int mode,mt19937_64&rng){
 vector<unsigned char>full(n*(b+1),1);
 if(mode<8){for(int i=0;i<n;i++){
  int maxk=(b-3)/4;int k=mode==0?i%(maxk+1):rng()%(maxk+1);
  auto s=lane(b,k,mode==0?0:rng()%(2*(k+1)*b+1));
  for(int j=0;j<b+1;j++)full[j*n+i]=s[j];
 }} else if(mode<12){for(int j=0;j<(int)full.size();j++)full[j]=(rng()%100)<(mode==8?50:mode==9?70:mode==10?85:95);}
 else {int block=1+rng()%n;for(int j=0;j<(int)full.size();j++)full[j]=(j/block)%(2+rng()%4)!=0;}
 if(c<(int)full.size())full.erase(full.begin(),full.end()-c);else full.insert(full.begin(),c-full.size(),1);
 if(mode>=2&&mode<8)for(int j=0;j<mode-1;j++)full[rng()%c]^=1;
 return full;
}
int main(int argc,char**argv){
 int maxn=argc>1?stoi(argv[1]):20, modes=argc>2?stoi(argv[2]):16;mt19937_64 rng(20261128);double best=0;long long tests=0,cut=0,totalsteps=0;ofstream out("results/perturb_search.jsonl");
 for(int n=2;n<=maxn;n++)for(int extra:{0,2,6,14}){
  int b=4*n-1+extra;
  for(int da=-2;da<=2;da++)for(int db=-2;db<=2;db++)for(int dc=-2;dc<=2;dc++){
   array<int,3>A={n+da,n*b+db,n*(b+1)+dc};sort(A.begin(),A.end());if(A[0]<1||A[0]==A[1]||A[1]==A[2]||gcd(gcd(A[0],A[1]),A[2])!=1||A[2]<=25)continue;
   int c=A[2];for(int mode=0;mode<modes;mode++){
    auto s=make_seed(n,b,c,mode,rng);auto res=period(A,s,min(5000000LL,8LL*c*c+10*c));tests++;totalsteps+=res.steps;if(!res.p){cut++;continue;}
    double ratio=double(res.p)/(double(c)*c);if(ratio>best){best=ratio;cout<<"BEST "<<A[0]<<","<<A[1]<<","<<A[2]<<" p="<<res.p<<" ratio="<<ratio<<" n="<<n<<" b="<<b<<" mode="<<mode<<" tests="<<tests<<endl;}
    if(ratio>.6){out<<"{\"a\":"<<A[0]<<",\"b\":"<<A[1]<<",\"c\":"<<c<<",\"period\":"<<res.p<<",\"seed\":\"";for(auto v:s)out<<int(v);out<<"\"}\n";out.flush();}
    if(res.p>=1LL*c*c){cerr<<"COUNTEREXAMPLE\n";return 0;}
   }
  }
  cout<<"DONE n="<<n<<" b="<<b<<" tests="<<tests<<" cut="<<cut<<" steps="<<totalsteps<<endl;
 }
 return 0;
}
