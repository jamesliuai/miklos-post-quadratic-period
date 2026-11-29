#include <z3++.h>
#include <fstream>
#include <iostream>
#include <string>
#include <map>
#include <tuple>
using namespace z3;using namespace std;
int main(int argc,char**argv){int R=argc>1?atoi(argv[1]):2;string mode=argc>2?argv[2]:"commute";context c;solver s(c);params pa(c);pa.set("timeout",10000u);s.set(pa);std::map<tuple<int,int,int>,expr>x;auto name=[](int i,int j,int k){return to_string(i)+"_"+to_string(j)+"_"+to_string(k);};for(int i=-R;i<=R;i++)for(int j=-R;j<=R;j++)for(int k=-R;k<=R;k++)x.emplace(make_tuple(i,j,k),c.bool_const(("x_"+name(i,j,k)).c_str()));auto X=[&](int i,int j,int k){return x.at(make_tuple(i,j,k));};for(int i=-R+1;i<=R;i++)for(int j=-R+1;j<=R;j++)for(int k=-R+1;k<=R;k++)s.add(X(i,j,k)==!(X(i-1,j,k)||X(i,j-1,k)||X(i,j,k-1)),("r_"+name(i,j,k)).c_str());
if(mode=="reverse"){s.add(!X(0,0,0),"m0");s.add(!X(1,0,0),"m1");s.add(!X(0,1,0),"m2");s.add(!X(0,0,1),"m3");}
else{s.add(X(0,0,0),"m0");s.add(X(2,0,0),"m1");s.add(X(1,1,0),"m2");s.add(X(1,-1,1),"m3");}
auto r=s.check();cout<<"R="<<R<<" mode="<<mode<<" "<<r<<endl;if(r==unsat){auto core=s.unsat_core();cout<<"core "<<core<<endl;}else if(r==sat&&argc<4){auto m=s.get_model();cout<<"local model losing points:";for(auto [v,e]:x)if(m.eval(e,true).is_true())cout<<" ("<<get<0>(v)<<","<<get<1>(v)<<","<<get<2>(v)<<")";cout<<endl;}
}
