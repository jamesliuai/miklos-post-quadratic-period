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
 int runs=argc>1?stoi(argv[1]):1000000;mt19937_64 rng(15020261128ULL);vector<Gene>pool;map<array<int,3>,long long>bestA;double best=0;long long cut=0,steps=0;ofstream out("results/perturb_multiples.jsonl");
 for(int run=0;run<runs;run++){
  Gene g;bool fresh=pool.empty()||rng()%4==0;
  if(fresh){int a=1+rng()%60,b=a+1+rng()%90,k=2+rng()%9;g.A={a,b,k*(a+b)};if(g.A[2]>1200||gcd(a,b)!=1){run--;continue;}g.s.resize(g.A[2]);int prob=45+rng()%54;for(auto&v:g.s)v=rng()%100<prob;}
  else{g=pool[rng()%pool.size()];rotate_seed(g,rng()%max(1LL,g.p));
   int mode=rng()%8;if(mode<5){int changes=mode<2?1:mode<4?2:1+rng()%12;for(int j=0;j<changes;j++)g.s[rng()%g.s.size()]^=1;}
   else{auto old=g;int a=g.A[0],b=g.A[1],k=g.A[2]/(a+b);int step=rng()%2?1:-1;if(mode==5)a+=step;else if(mode==6)b+=step;else k+=step;if(a<1||b<=a||k<2||k*(a+b)>1200||gcd(a,b)!=1){run--;continue;}int c=k*(a+b);g.A={a,b,c};if(c<(int)g.s.size())g.s.erase(g.s.begin(),g.s.end()-c);else{auto seq=old.s;for(int j=0;j<old.p+(c-(int)old.s.size());j++)seq.push_back(1-(seq[seq.size()-old.A[0]]&seq[seq.size()-old.A[1]]&seq[seq.size()-old.A[2]]));g.s=vector<unsigned char>(seq.end()-c,seq.end());}}
  }
  auto r=period_cycle(g,8000000);steps+=r.steps;if(!r.p){cut++;continue;}int c=g.A[2];double ratio=double(r.p)/(c*c);g.score=double(r.p)/c;
  if(ratio>best){best=ratio;cout<<"BEST A="<<g.A[0]<<","<<g.A[1]<<","<<c<<" p="<<r.p<<" ratio="<<ratio<<" run="<<run<<endl;}
  bool improved=r.p>bestA[g.A];if(improved){bestA[g.A]=r.p;if(g.score>2){out<<"{\"a\":"<<g.A[0]<<",\"b\":"<<g.A[1]<<",\"c\":"<<c<<",\"period\":"<<r.p<<",\"seed\":\"";for(auto v:g.s)out<<int(v);out<<"\"}\n";out.flush();}}
  if(r.p>=1LL*c*c){cerr<<"COUNTEREXAMPLE\n";return 0;}
  if(g.score>2&&improved){for(int j=0;j<(int)pool.size();j++)if(pool[j].A==g.A){pool.erase(pool.begin()+j);break;}pool.push_back(g);}
  if(pool.size()>512){int weakest=0;double weakestscore=1e100;for(int j=0;j<(int)pool.size();j++){double score=pool[j].score/(1+0.002*pool[j].A[2]);if(score<weakestscore){weakestscore=score;weakest=j;}}pool.erase(pool.begin()+weakest);}
  if(run%10000==0)cout<<"PROGRESS run="<<run<<" triples="<<bestA.size()<<" pool="<<pool.size()<<" cut="<<cut<<" steps="<<steps<<endl;
 }cout<<"DONE runs="<<runs<<" triples="<<bestA.size()<<" pool="<<pool.size()<<" cut="<<cut<<" steps="<<steps<<endl;
}
