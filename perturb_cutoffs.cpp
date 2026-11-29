#define main oldmain
#include "perturb_search.cpp"
#undef main
int main(){mt19937_64 rng(20261128);long long tests=0,cuts=0;ofstream out("results/perturb_cutoffs.jsonl");
for(int n=2;n<=24;n++)for(int extra:{0,2,6,14}){int b=4*n-1+extra;
 for(int da=-2;da<=2;da++)for(int db=-2;db<=2;db++)for(int dc=-2;dc<=2;dc++){
 array<int,3>A={n+da,n*b+db,n*(b+1)+dc};sort(A.begin(),A.end());if(A[0]<1||A[0]==A[1]||A[1]==A[2]||gcd(gcd(A[0],A[1]),A[2])!=1||A[2]<=25)continue;int c=A[2];
 for(int mode=0;mode<16;mode++){auto s=make_seed(n,b,c,mode,rng);tests++;if(n<24||extra<6)continue;auto r=period(A,s,5000000);if(r.p)continue;cuts++;auto full=period(A,s,8LL*c*c+10*c);cout<<"CUT "<<cuts<<" A="<<A[0]<<","<<A[1]<<","<<c<<" p="<<full.p<<" ratio="<<double(full.p)/(c*c)<<" steps="<<full.steps<<endl;
 out<<"{\"a\":"<<A[0]<<",\"b\":"<<A[1]<<",\"c\":"<<c<<",\"period\":"<<full.p<<",\"steps\":"<<full.steps<<",\"seed\":\"";for(auto v:s)out<<int(v);out<<"\"}\n";out.flush();
 if(full.p>=1LL*c*c){cerr<<"COUNTEREXAMPLE\n";return 0;}
 }
 }}cout<<"DONE tests="<<tests<<" cuts="<<cuts<<endl;
}
