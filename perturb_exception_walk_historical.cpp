#define main oldmain
#include "perturb_search.cpp"
#undef main
#include <map>
struct Gene {array<int,3>A; vector<unsigned char>s;long long p=0;double score=0;};
Result period_cycle(Gene&g,long long cap){
 int c=g.A[2];auto&A=g.A; vector<unsigned char>s(g.s),saved(g.s);int pos=0;U h=0,base=1000000007ULL,mult=1;
 for(int i=0;i<c;i++){h=h*base+s[i];if(i<c-1)mult*=base;}U checkpoint=h;long long power=1,lam=0;
 for(long long t=1;t<=cap;t++){
  int ia=pos+c-A[0];if(ia>=c)ia-=c;int ib=pos+c-A[1];if(ib>=c)ib-=c;
  auto v=1-(s[ia]&s[ib]&s[pos]);h=(h-s[pos]*mult)*base+v;s[pos]=v;if(++pos==c)pos=0;lam++;
  if(h==checkpoint){bool eq=true;for(int j=0;j<c;j++)if(s[(pos+j)%c]!=saved[j]){eq=false;break;}if(eq){g.s=saved;g.p=lam;return{lam,t};}}
  if(lam==power){for(int j=0;j<c;j++)saved[j]=s[(pos+j)%c];checkpoint=h;power*=2;lam=0;}
 }return{0,cap};
}
void rotate_seed(Gene&g,int phase){for(int i=0;i<phase;i++){auto&s=g.s;auto&A=g.A;int c=A[2];s.push_back(1-(s[s.size()-A[0]]&s[s.size()-A[1]]&s[s.size()-c]));}g.s.erase(g.s.begin(),g.s.end()-g.A[2]);}
int main(int argc,char**argv){
 int runs=argc>1?stoi(argv[1]):1000000;mt19937_64 rng(13120261128ULL);array<array<int,3>,8> exceptional={{{11,16,20},{3,11,21},{7,17,23},{10,21,23},{5,11,24},{11,16,25},{16,21,25},{13,23,25}}};
 array<string,8> es={"01011111011","0010110","010010011","00101111","01100011010","01101001111","0010111101111011","0011010011111"};
 vector<Gene> pool;map<array<int,3>,long long> bestA;map<array<int,3>,int> countA;double best=0;long long cut=0,steps=0;ofstream out("results/perturb_exception_walk.jsonl");
 for(int idx=0;idx<8;idx++){Gene g;g.A=exceptional[idx];g.s.resize(g.A[2]-es[idx].size(),1);for(char v:es[idx])g.s.push_back(v-'0');auto r=period_cycle(g,2000000);g.score=double(r.p)/g.A[2];if(g.score>2){pool.push_back(g);countA[g.A]++;bestA[g.A]=r.p;cout<<"INITIAL "<<idx<<" p="<<r.p<<std::endl;}}
 for(int run=0;run<runs;run++){
  Gene g;bool fresh=pool.empty()||rng()%5==0;
  if(fresh){int mode=rng()%5;
   if(mode<3){int idx=rng()%8,scale=2+rng()%20;g.A=exceptional[idx];for(auto&v:g.A)v=scale*v+int(rng()%7)-3;
    string raw=es[idx];for(char b:raw)for(int j=0;j<scale;j++)g.s.push_back(b-'0');
   }else if(mode==3){int a=1+rng()%170,b=a+1+rng()%(512-a);g.A={a,b,a+b+int(rng()%9)-4};}
   else{int c=26+rng()%487,b=2+rng()%(c-2),a=1+rng()%(b-1);g.A={a,b,c};}
   sort(g.A.begin(),g.A.end());if(g.A[0]<1||g.A[2]>512||g.A[2]<20||g.A[0]==g.A[1]||g.A[1]==g.A[2]||(g.A[2]%(g.A[0]+g.A[1])==0)||gcd(gcd(g.A[0],g.A[1]),g.A[2])!=1){run--;continue;}
   int c=g.A[2];if(g.s.empty()||rng()%2){g.s.resize(c);int prob=50+rng()%46;for(auto&v:g.s)v=rng()%100<prob;}else{if(g.s.size()>c)g.s.erase(g.s.begin(),g.s.end()-c);else g.s.insert(g.s.begin(),c-g.s.size(),1);}
  }else{
   g=pool[rng()%pool.size()];rotate_seed(g,rng()%max(1LL,g.p));
   int mode=rng()%8;if(mode<5){int changes=mode<2?1:mode<4?2:1+rng()%12;for(int j=0;j<changes;j++)g.s[rng()%g.s.size()]^=1;}
   else{int step=mode==5?1:mode==6?2:1+rng()%7;g.A[rng()%3]+=rng()%2?step:-step;sort(g.A.begin(),g.A.end());if(g.A[0]<1||g.A[2]>512||g.A[2]<20||g.A[0]==g.A[1]||g.A[1]==g.A[2]||(g.A[2]%(g.A[0]+g.A[1])==0)||gcd(gcd(g.A[0],g.A[1]),g.A[2])!=1){run--;continue;}int c=g.A[2];if(g.s.size()>c)g.s.erase(g.s.begin(),g.s.end()-c);else g.s.insert(g.s.begin(),c-g.s.size(),1);}
  }
  auto original=g.s;auto r=period_cycle(g,2000000);steps+=r.steps;if(!r.p){cut++;continue;}int c=g.A[2];double ratio=double(r.p)/(c*c);g.score=double(r.p)/c;
  if(ratio>best){best=ratio;cout<<"BEST A="<<g.A[0]<<","<<g.A[1]<<","<<c<<" p="<<r.p<<" ratio="<<ratio<<" run="<<run<<endl;}
  bool improved=r.p>bestA[g.A];if(improved){bestA[g.A]=r.p;if(double(r.p)/c>3.0){out<<"{\"a\":"<<g.A[0]<<",\"b\":"<<g.A[1]<<",\"c\":"<<c<<",\"period\":"<<r.p<<",\"seed\":\"";for(auto v:g.s)out<<int(v);out<<"\"}\n";out.flush();}}
  if(c>25&&r.p>=1LL*c*c){cerr<<"COUNTEREXAMPLE\n";return 0;}
  // Retain separate period regimes and favor long cycles while keeping mutation diversity.
  if(g.score>2.2&&improved){for(int j=0;j<(int)pool.size();j++)if(pool[j].A==g.A){pool.erase(pool.begin()+j);break;}pool.push_back(g);countA[g.A]=1;}
  if(pool.size()>512){int weakest=0;double weakestscore=1e100;for(int j=0;j<(int)pool.size();j++){double score=pool[j].score/(1+0.002*pool[j].A[2]);if(score<weakestscore){weakestscore=score;weakest=j;}}countA[pool[weakest].A]--;pool.erase(pool.begin()+weakest);}
  if(run%10000==0)cout<<"PROGRESS run="<<run<<" triples="<<bestA.size()<<" pool="<<pool.size()<<" cut="<<cut<<" steps="<<steps<<endl;
 }
 cout<<"DONE runs="<<runs<<" triples="<<bestA.size()<<" pool="<<pool.size()<<" cut="<<cut<<" steps="<<steps<<endl;
}
