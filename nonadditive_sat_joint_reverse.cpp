#include <z3++.h>
#include <chrono>
#include <fstream>
#include <iostream>
#include <vector>
#include <string>
using namespace z3;
int main(int argc,char**argv){int p=argc>1?atoi(argv[1]):31,ms=argc>2?atoi(argv[2]):10000;bool fixed=argc>3?atoi(argv[3]):true;context c;solver s(c,"QF_FD");params pa(c);pa.set("timeout",(unsigned)ms);s.set(pa);expr_vector x(c),y(c);for(int i=0;i<p;i++)x.push_back(c.bool_const(("x"+std::to_string(i)).c_str()));for(int d=1;d<p;d++)y.push_back(c.bool_const(("y"+std::to_string(d)).c_str()));std::vector<int>co(p-1,1);s.add(pbeq(y,co.data(),3));if(fixed)s.add(y[0]);s.add(!x[0]);for(int d=1;d<p;d++)s.add(!y[d-1]||!x[d]);for(int i=0;i<p;i++){expr_vector cv(c);cv.push_back(x[i]);for(int d=1;d<p;d++){s.add(!y[d-1]||!x[i]||!x[(i+p-d)%p]);cv.push_back(y[d-1]&&x[(i+p-d)%p]);}s.add(mk_or(cv));}auto start=std::chrono::steady_clock::now();auto r=s.check();std::cout<<"p="<<p<<" fixed1="<<fixed<<" "<<r<<" sec="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();if(r==sat){auto m=s.get_model();std::string path="results/nonadditive_sat_joint_reverse_"+std::to_string(p)+".json";std::ofstream f(path);f<<"{\"moves\":[";bool first=true;for(int d=1;d<p;d++)if(m.eval(y[d-1],true).is_true()){if(!first)f<<",";f<<d;first=false;}f<<"],\"period\":"<<p<<",\"word\":\"";for(int i=0;i<p;i++)f<<(m.eval(x[i],true).is_true()?'0':'1');f<<"\"}\n";std::cout<<" MODEL="<<path;}std::cout<<std::endl;}
