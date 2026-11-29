#include <z3++.h>
#include <chrono>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace z3;
int main(int argc,char**argv){
 if(argc<8){std::cerr<<"Usage: sat_range a b c lower upper timeout_ms outfile\n";return 2;}
 int a=atoi(argv[1]),b=atoi(argv[2]),c=atoi(argv[3]),lo=atoi(argv[4]),hi=atoi(argv[5]),ms=atoi(argv[6]);
 context ctx;solver s(ctx,"QF_FD");params ps(ctx);ps.set("timeout",(unsigned)ms);s.set(ps);expr_vector x(ctx);
 for(int i=0;i<hi+c;i++)x.push_back(ctx.bool_const(("x"+std::to_string(i)).c_str()));s.add(x[0]);
 for(int i=c;i<hi+c;i++){s.add(!x[i]||!x[i-a]);s.add(!x[i]||!x[i-b]);s.add(!x[i]||!x[i-c]);s.add(x[i]||x[i-a]||x[i-b]||x[i-c]);}
 for(int q=1;q<lo;q++){expr_vector unequal(ctx);for(int i=0;i<c;i++)unequal.push_back(x[i]!=x[i+q]);s.add(mk_or(unequal));}
 expr_vector closed(ctx);for(int q=lo;q<=hi;q++){expr k=ctx.bool_const(("k"+std::to_string(q)).c_str());closed.push_back(k);for(int i=0;i<c;i++)s.add(implies(k,x[i]==x[i+q]));}s.add(mk_or(closed));
 auto start=std::chrono::steady_clock::now();auto res=s.check();std::cout<<"A="<<a<<","<<b<<","<<c<<" range="<<lo<<":"<<hi<<" result="<<res<<" elapsed="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
 if(res==sat){auto m=s.get_model();int p=0;for(int q=lo;q<=hi;q++){bool ok=1;for(int i=0;i<c;i++)if(m.eval(x[i],true).is_true()!=m.eval(x[i+q],true).is_true()){ok=0;break;}if(ok){p=q;break;}}std::string w;for(int i=0;i<p;i++)w+=m.eval(x[i],true).is_true()?'0':'1';std::ofstream out(argv[7]);out<<"{\"moves\":["<<a<<","<<b<<","<<c<<"],\"period\":"<<p<<",\"word\":\""<<w<<"\"}\n";std::cout<<" period="<<p;}
 if(res==unknown)std::cout<<" reason="<<s.reason_unknown();std::cout<<std::endl;
}
