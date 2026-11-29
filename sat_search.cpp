#include <z3++.h>
#include <algorithm>
#include <chrono>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace z3;
int main(int argc,char**argv){
 if(argc<7){std::cerr<<"Usage: sat_search A B C PERIOD TIMEOUT_MS OUTFILE [SEED] [LOSING_COUNT]\nA=0 for simultaneous move synthesis, B=0 unrestricted or B>0 fixed smallest move\n";return 2;}
 int a=atoi(argv[1]),b=atoi(argv[2]),c=atoi(argv[3]),p=atoi(argv[4]),ms=atoi(argv[5]);std::string output=argv[6];
 context ctx; solver s(ctx,"QF_FD");params ps(ctx);ps.set("timeout",(unsigned)ms);ps.set("random_seed",(unsigned)(argc>7?atoi(argv[7]):1));s.set(ps);
 expr_vector x(ctx);for(int i=0;i<p;i++)x.push_back(ctx.bool_const(("x"+std::to_string(i)).c_str()));
 s.add(x[0]);
 if(argc>8){std::vector<int> counts(p,1);s.add(pbeq(x,counts.data(),atoi(argv[8])));}
 expr_vector y(ctx);
 if(a){for(int i=0;i<p;i++){s.add(!x[i]||!x[(i+p-a%p)%p]);s.add(!x[i]||!x[(i+p-b%p)%p]);s.add(!x[i]||!x[(i+p-c%p)%p]);s.add(x[i]||x[(i+p-a%p)%p]||x[(i+p-b%p)%p]||x[(i+p-c%p)%p]);}}
 else{
  for(int d=1;d<=c;d++)y.push_back(ctx.bool_const(("y"+std::to_string(d)).c_str()));
  std::vector<int> coeff(c,1);s.add(pbeq(y,coeff.data(),3));s.add(y[c-1]);if(b>0){s.add(y[b-1]);for(int d=1;d<b;d++)s.add(!y[d-1]);}
  for(int i=0;i<p;i++){
   expr_vector cover(ctx);cover.push_back(x[i]);
   for(int d=1;d<=c;d++){
    s.add(!y[d-1]||!x[i]||!x[(i+p-d%p)%p]);cover.push_back(y[d-1]&&x[(i+p-d%p)%p]);
   }s.add(mk_or(cover));
  }
  for(int q=2;q<=c;q++){bool prime=1;for(int d=2;d*d<=q;d++)if(q%d==0)prime=0;if(!prime||c%q)continue;expr_vector copr(ctx);for(int d=1;d<=c;d++)if(d%q)copr.push_back(y[d-1]);s.add(mk_or(copr));}
 }
 int rem=p;for(int q=2;q<=rem;q++){if(rem%q)continue;while(rem%q==0)rem/=q;expr_vector prim(ctx);int t=p/q;for(int i=0;i<p;i++)prim.push_back(x[i]!=x[(i+t)%p]);s.add(mk_or(prim));}
 auto start=std::chrono::steady_clock::now();auto res=s.check();auto elapsed=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
 std::cout<<"a="<<a<<" b="<<b<<" c="<<c<<" p="<<p<<" result="<<res<<" elapsed="<<elapsed;
 if(res==sat){auto m=s.get_model();std::vector<int> moves;if(a)moves={a,b,c};else for(int d=1;d<=c;d++)if(m.eval(y[d-1],true).is_true())moves.push_back(d);std::string w;for(int i=0;i<p;i++)w+=m.eval(x[i],true).is_true()?'0':'1';
  std::ofstream out(output);out<<"{\"moves\":["<<moves[0]<<","<<moves[1]<<","<<moves[2]<<"],\"period\":"<<p<<",\"word\":\""<<w<<"\"}\n";std::cout<<" MOVES="<<moves[0]<<","<<moves[1]<<","<<moves[2]<<" output="<<output;
 }else if(res==unknown)std::cout<<" reason="<<s.reason_unknown();std::cout<<std::endl;return 0;
}
