#include <z3++.h>
#include <algorithm>
#include <chrono>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace z3;
int main(int argc,char**argv){if(argc<7)return 2;int a=atoi(argv[1]),b=atoi(argv[2]),c=atoi(argv[3]),p=atoi(argv[4]),ms=atoi(argv[5]);context ctx;solver s(ctx,"QF_FD");params ps(ctx);ps.set("timeout",(unsigned)ms);s.set(ps);expr_vector x(ctx);for(int i=0;i<p;i++)x.push_back(ctx.bool_const(("x"+std::to_string(i)).c_str()));auto I=[p](int n){return (n%p+p)%p;};for(int i=0;i<p;i++){s.add(!x[i]||!x[I(i-a)]);s.add(!x[i]||!x[I(i-b)]);s.add(!x[i]||!x[I(i-c)]);s.add(x[i]||x[I(i-a)]||x[I(i-b)]||x[I(i-c)]);}
std::string mode=argc>7?argv[7]:"reverse";
if(mode=="reverse"){s.add(!x[0]);s.add(!x[I(a)]);s.add(!x[I(b)]);s.add(!x[I(c)]);}
else{
// Test lifted commutation of U_ab,U_ac at a losing zero. A short
// pair step means no negative third-axis component.
s.add(x[0]);expr s0=x[I(a+b)];expr t0=x[I(a+c)];
// T after S has choice at scalar (a+b ifs0 elsea+b-c)+a+c.
expr ts=ite(s0,x[I(2*a+b+c)],x[I(2*a+b)]);
// S after T has choice at scalar (a+c ift0 elsea+c-b)+a+b.
expr st=ite(t0,x[I(2*a+b+c)],x[I(2*a+c)]);
// Lifted displacements equal iff original shortchoices propagate.
s.add((s0!=st)||(t0!=ts));
}
auto t=std::chrono::steady_clock::now();auto r=s.check();std::cout<<a<<","<<b<<","<<c<<" p="<<p<<" mode="<<mode<<" "<<r<<" sec="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count();if(r==sat){auto m=s.get_model();std::ofstream f(argv[6]);f<<"{\"moves\":["<<a<<","<<b<<","<<c<<"],\"period\":"<<p<<",\"word\":\"";for(int i=0;i<p;i++)f<<(m.eval(x[i],true).is_true()?'0':'1');f<<"\"}\n";std::cout<<" MODEL="<<argv[6];}std::cout<<std::endl;
}
