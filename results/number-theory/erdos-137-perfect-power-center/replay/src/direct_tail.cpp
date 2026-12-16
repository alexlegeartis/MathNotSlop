// Two exact arithmetic checks of the B>=400000 tail of Erdos #137, k=3.
// C++17 (GMP only for analytically certified search bounds).
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <gmpxx.h>

using U=__uint128_t;
using I=uint64_t;
constexpr unsigned S=32768;
constexpr unsigned FIRST=400000, LAST[2]={1215014,735017};
constexpr int EXPB[2]={1218,609}, EXPR[2]={400,200}, EXPC[2]={26300,12200};

mpz_class power(unsigned a,unsigned n) {
  mpz_class z;mpz_ui_pow_ui(z.get_mpz_t(),a,n);return z;
}
mpz_class limit(int c) { return mpz_class(1)<<EXPC[c]; }
unsigned rooted_floor(const mpz_class& a,unsigned n) {
  mpz_class z;mpz_root(z.get_mpz_t(),a.get_mpz_t(),n);
  assert(mpz_fits_uint_p(z.get_mpz_t()));
  return unsigned(z.get_ui());
}
std::string show(U x) {
  std::string out;
  do {out.push_back(char('0'+x%10));x/=10;} while (x);
  std::reverse(out.begin(),out.end());
  return out;
}
U odd(U x) {
  assert(x>0);
  while((x&1)==0)x>>=1;
  return x;
}
U powu(U a,unsigned e) {
  U z=1;while(e--)z*=a;return z;
}
bool square_or_cube(U x) {
  assert(0<x && x<(U(1)<<75));
  for(unsigned e=2;e<=3;e++){
    I lo=0, hi=I(1)<<(e==2?38:25);
    while(hi-lo>1){
      I h=lo+(hi-lo)/2;
      if(powu(h,e)<=x)lo=h;else hi=h;
    }
    if(powu(lo,e)==x)return true;
  }
  return false;
}
std::vector<unsigned> primes() {
  std::vector<uint8_t> w(S,1);w[0]=w[1]=0;
  for(unsigned p=2;p*p<S;p++)if(w[p])for(unsigned m=p*p;m<S;m+=p)w[m]=0;
  std::vector<unsigned> out;
  for(unsigned p=3;p<S;p++)if(w[p])out.push_back(p);
  return out;
}
bool strip(U& u,unsigned p) {
  if(u%p!=0)return true;
  u/=p;
  if(u%p!=0)return false;
  do{u/=p;}while(u%p==0);
  return true;
}
// Returns 0 only if both neighbors have powerful odd parts;
// 1 and 2 denote simple-prime and remaining-cofactor exclusions.
int fast(U n,const std::vector<unsigned>& ps) {
  U a=odd(n-1), b=odd(n+1);
  for(unsigned p:ps) {
    // The two odd parts may share no odd prime.
    unsigned p2=p*p, m=unsigned(n%p2), r=m%p;
    if(r==1) {
      if(m!=1)return 1;
      assert(a%p2==0);do{a/=p;}while(a%p==0);
    } else if(r==p-1) {
      if(m!=p2-1)return 1;
      assert(b%p2==0);do{b/=p;}while(b%p==0);
    }
    if(a==1&&b==1)return 0;
  }
  return square_or_cube(a)&&square_or_cube(b)?0:2;
}
int referee(U n,const std::vector<unsigned>& ps) {
  U a=odd(n-1),b=odd(n+1);
  for(unsigned p:ps) {
    if(!strip(a,p)||!strip(b,p))return 1;
    if(a==1&&b==1)return 0;
  }
  return square_or_cube(a)&&square_or_cube(b)?0:2;
}
bool belongs(int c,unsigned r,unsigned B) {
  if((B&1)==0)return false;
  if(c==0)return (r%9==1||r%9==8)&&B%3!=0;
  return r%3==0||B%3==0;
}
struct Counts {
  I raw=0,squarefree=0,simple=0,residual=0,hit=0;
  void add(const Counts& c) {
    raw+=c.raw;squarefree+=c.squarefree;simple+=c.simple;residual+=c.residual;hit+=c.hit;
  }
};
void tab(const Counts& c) {
  assert(c.squarefree==c.simple+c.residual+c.hit && c.raw>=c.squarefree);
  std::cout<<' '<<c.raw<<' '<<c.squarefree<<' '<<c.simple<<' '<<c.residual<<' '<<c.hit;
}
int main(int argc,char** argv) {
  assert(argc==2);
  bool ref=std::string(argv[1])=="referee";
  assert(ref||std::string(argv[1])=="fast");
  mpz_class small_max=(mpz_class(1)<<75)-1, mx;
  mpz_pow_ui(mx.get_mpz_t(),small_max.get_mpz_t(),200);
  assert(mx*power(FIRST,618)>limit(0));
  const auto ps=primes();
  assert(ps.size()==3511 && ps.back()==32749);
  std::vector<uint8_t> sq(LAST[0]+1,1);
  for(unsigned d=3;d*d<=LAST[0];d+=2)
    for(unsigned b=d*d;b<=LAST[0];b+=d*d)sq[b]=0;
  unsigned rmax[2];
  for(int c=0;c<2;c++)rmax[c]=rooted_floor(limit(c)/power(FIRST,EXPB[c]),EXPR[c]);
  assert(rmax[0]==542 && rmax[1]==20);
  for(unsigned e=0;e<144;e++){
    // Reference the original exponent-one definition on a tiny full block.
    U n=2*e+3;
    bool wanted=true;
    for(unsigned d=3;d<=n+1;d+=2) {
      bool prime=true;
      for(unsigned p=2;p*p<=d;p++)if(d%p==0){prime=false;break;}
      if(prime&&(((n-1)%d==0&&(n-1)%(d*d)!=0)||
                ((n+1)%d==0&&(n+1)%(d*d)!=0)))wanted=false;
    }
    assert((fast(n,ps)==0)==wanted && (referee(n,ps)==0)==wanted);
  }
  std::cout<<"START "<<argv[1]<<' '<<FIRST<<' '<<LAST[0]<<' '<<rmax[0]<<' '<<rmax[1]<<' '<<ps.size()<<'\n';
  for(int c=0;c<2;c++){
    Counts total;
    for(unsigned r=3;r<=rmax[c];r+=2) {
      if(c==0 && !(r%9==1||r%9==8))continue;
      const mpz_class den=power(r,EXPR[c]), top=limit(c);
      unsigned Bmax=std::min(LAST[c],rooted_floor(top/den,EXPB[c]));
      if(Bmax<FIRST)continue;
      assert(power(Bmax,EXPB[c])*den<=top);
      assert(Bmax==LAST[c]||power(Bmax+1,EXPB[c])*den>top);
      Counts cc;
      for(unsigned B=FIRST|1;B<=Bmax;B+=2) {
        if(!belongs(c,r,B))continue;
        ++cc.raw;
        if(!sq[B])continue;
        ++cc.squarefree;
        U N=U(B)*B*B*r*r;
        assert(N>1 && (N&1) && N+1<(U(1)<<75) && (N-1)%4!=(N+1)%4);
        assert((N%3!=0)==(c==0));
        int outcome=ref?referee(N,ps):fast(N,ps);
        if(outcome==1)++cc.simple;
        else if(outcome==2)++cc.residual;
        else {
          ++cc.hit;
          std::cout<<"HIT "<<c<<' '<<B<<' '<<r<<' '<<show(N)<<' '<<show(odd(N-1))<<' '<<show(odd(N+1))<<'\n';
        }
      }
      std::cout<<"ROW "<<c<<' '<<r<<' '<<Bmax;tab(cc);std::cout<<'\n';
      total.add(cc);
    }
    std::cout<<"TOTAL "<<c;tab(total);std::cout<<'\n';
  }
  std::cout<<"DONE\n";
}
