// Private exact pilot for Erdős #137, k=3, odd center.
// Lattice search adapted mathematically from OpenAI EMW §16 (2026); no original code copied.
// GNU C++17 + GMP. Usage: search H_bits [b_min b_max]. Covers N*b^3<=2^H_bits.
#include <array>
#include <cmath>
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include <gmpxx.h>
using Z=__int128_t; using U=__uint128_t; using I=int64_t;
struct E{ Z x,y; };
E operator+(E a,E b){return {a.x+b.x,a.y+b.y};}
E operator-(E a,E b){return {a.x-b.x,a.y-b.y};}
E operator*(Z z,E a){return {z*a.x,z*a.y};}
I B,T,Q; // b=kernel, omega^2=T*omega-Q in maximal order.
E mul(E a,E b){return {a.x*b.x-Q*a.y*b.y,a.x*b.y+a.y*b.x+T*a.y*b.y};}
E powE(E a,int n){E b{1,0};while(n--)b=mul(b,a);return b;}
E bar(E a){return {a.x+T*a.y,-a.y};}
Z tr(E a){return 2*a.x+T*a.y;}
Z norm(E a){return a.x*a.x+T*a.x*a.y+Q*a.y*a.y;}
Z absZ(Z a){return a<0?-a:a;}
Z gcdZ(Z a,Z b){a=absZ(a);b=absZ(b);while(b){Z t=a%b;a=b;b=t;}return a;}
mpz_class big(Z n) {
  assert(n>=0); U z=U(n); uint64_t a[2]={uint64_t(z),uint64_t(z>>64)};
  mpz_class x;mpz_import(x.get_mpz_t(),2,-1,8,0,0,a);return x;
}
Z small(const mpz_class& v) {
  assert(v>=0 && mpz_sizeinbase(v.get_mpz_t(),2)<=127);
  uint64_t a[2]={0,0};size_t ct;
  mpz_export(a,&ct,-1,8,0,0,v.get_mpz_t());
  return Z(U(a[0])+(U(a[1])<<64));
}
Z powZ(Z x,int d){Z z=1;while(d--)z*=x;return z;}
mpz_class powG(const mpz_class& x,int d){mpz_class z;mpz_pow_ui(z.get_mpz_t(),x.get_mpz_t(),d);return z;}
Z rootG(const mpz_class& x,int d){mpz_class y;mpz_root(y.get_mpz_t(),x.get_mpz_t(),d);return small(y);}
struct Lattice {E u,v;Z den;};
Lattice build(I a,E g,int e) {
  Z d=powZ(a,e),h=d;E v{0,0};
  for(int j=1;j<=e;j++){
    E w=powZ(a,e-j)*powE(g,j);
    w.x%=h;
    while(w.y){ Z q=v.y/w.y; v=v-q*w; v.x%=h; std::swap(v,w);}
    h=gcdZ(h,w.x);v.x%=h;
  }
  if(v.y<0)v=-Z(1)*v;
  assert(h>0&&v.y>0&&h*v.y==d);
  return {{h,0},v,d};
}
Z q(E u,Z d){Z n=norm(u);assert(n%d==0);return n/d;}
Z twiceDot(E u,E v,Z d){Z z=tr(mul(u,bar(v)));assert(z%d==0);return z/d;}
Lattice reduce(Lattice l){
  auto& u=l.u;auto& v=l.v; Z d=l.den;
  for(;;){
    if(q(u,d)>q(v,d))std::swap(u,v);
    Z D=q(u,d), S=twiceDot(u,v,d); assert(D>0);
    if(S>0){v=-Z(1)*v;S=-S;}
    if(S>=-D)return l;
    Z z=(-S+D)/(2*D);assert(z>0);
    v=v+z*u;
  }
}
std::array<E,4> rays(const Lattice& l){return {l.u,l.u+l.v,l.v,-Z(1)*l.u};}
struct Stats { uint64_t forms=0, sm=0, tree=0, hits=0, raw=0; } stats;
uint64_t modeForms[3]={}, modeShort[3]={}, modeHit[3]={};
struct Context {int mode, target; Z den6;mpz_class limit,H;};
struct Long {const Context& c; int r; uint64_t sm; mpz_class fac;Z stop;};
void hit(const Long& j,Z f,Z n){
  if(absZ(f)!=j.c.target || n>j.stop)return;
  ++stats.raw;
  mpz_class M=j.fac*powG(big(n),j.r), N;
  if(j.c.mode==1) N=4*M-1;
  else{ if(!mpz_divisible_2exp_p(M.get_mpz_t(),2))return; N=M/4-1;}
  if(N<=1||!mpz_odd_p(N.get_mpz_t()))return;
  unsigned r16=mpz_fdiv_ui(N.get_mpz_t(),16);
  if(j.c.mode==1 && r16==7)return; // val_2(N+1)=3 is covered by mode 2.
  if(j.c.mode==2 && r16!=7)return;
  if(j.c.mode==0 && r16%4!=1)return;
  if(j.c.mode==1 && r16%4!=3)return;
  mpz_class b3=powG(mpz_class(B),3);
  if(!mpz_divisible_p(N.get_mpz_t(),b3.get_mpz_t()))return;
  if(N*b3>j.c.H)return;
  mpz_class r=N/b3;
  if(!mpz_perfect_square_p(r.get_mpz_t()))return;
  ++stats.hits;++modeHit[j.c.mode];
  mpz_class D=j.r==2?big(n):big(j.sm), E=j.r==2?big(j.sm):big(n);
  std::cout<<"hit "<<j.c.mode<<' '<<B<<' '<<N<<' '<<D<<' '<<E<<"\n";
}
using F=std::array<Z,4>;
const int choose[4][4]={{1,0,0,0},{1,1,0,0},{1,2,1,0},{1,3,3,1}};
void visit(const Long& j,F c,Z q0,Z dot,Z q1){
  assert(dot>=0);
  int r=j.r;
  for(;;){
    ++stats.tree;
    if(q0>j.stop || q1>j.stop)return;
    bool p=false,m=false;Z sum=0;
    for(int i=0;i<=r;i++){p|=c[i]>0;m|=c[i]<0;sum+=choose[r][i]*c[i];}
    if(!(p&&m) && absZ(sum)>j.c.target)return;
    Z q2=q0+dot+q1;if(q2>j.stop)return;
    F ca{},cb=c;
    for(int k=r;k>=0;k--){ca[r-k]=cb[0]; for(int i=0;i<k;i++)cb[i]+=cb[i+1];}
    assert(ca[r]==cb[0] && ca[r]==sum);
    hit(j,ca[r],q2);
    Z d0=2*q0+dot,d1=2*q1+dot;
    if(q0<=q1){visit(j,cb,q2,d1,q1);c=ca;dot=d0;q1=q2;}
    else{visit(j,ca,q0,d0,q2);c=cb;dot=d1;q0=q2;}
  }
}
void partner(const Context& c,uint64_t s,E sm,const Lattice& L,int r) {
  ++stats.sm;++modeShort[c.mode];
  mpz_class fac=powG(big(s),5-r);
  Long j{c,r,s,fac,rootG(c.limit/fac,r)};
  auto u=rays(L);E fixed=powE(sm,5-r);
  for(int i=0;i<3;i++){
    Z q0=q(u[i],L.den),q1=q(u[i+1],L.den);
    if(q0>j.stop)continue;
    Z f0=tr(mul(fixed,powE(u[i],r)));assert(f0%c.den6==0);
    hit(j,f0/c.den6,q0);
    if(q1>j.stop)continue;
    F f{f0/c.den6,0,0,0};
    for(int h=1;h<=r;h++){
      Z t=tr(mul(fixed,mul(powE(u[i],r-h),powE(u[i+1],h))));
      assert(t%c.den6==0); f[h]=t/c.den6;
    }
    visit(j,f,q0,twiceDot(u[i],u[i+1],L.den),q1);
  }
}
#include "final_cf.inc"
#include "mod_sieve.inc"
#include "universal.inc"
void shortside(const Context& c,const Lattice& S,const Lattice& L,I cap,int r){
  
  auto u=rays(S);
  std::vector<short137::Table> smalltabs;std::vector<universal137::Plan> us;
  if(B<=4097 && cap>=256){smalltabs.push_back(short137::buildtable(c,S,L,r,3));}
  if(B<=4097 && cap>=256){
    Z ix=S.den;
    for(int p:{5,7,11,13}) if(ix%p!=0)us.push_back(universal137::plan(p,r,c.mode));
  }
  for(int i=0;i<3;i++){
    I A=q(u[i],S.den),C=q(u[i+1],S.den),D=twiceDot(u[i],u[i+1],S.den);
    assert(A>0&&C>0&&D>=0);
    for(I j=1;Z(A)*j*j<=cap;j++){
      I n0=A*j*j;
      for(I k=0;;k++){
        Z z=Z(n0)+Z(D)*j*k+Z(C)*k*k;if(z>cap)break;I m=I(z);
        if(std::gcd(j,k)!=1||std::gcd(m,B)!=1)continue;
        if(c.mode==0){ if(r==3 ? m%2==0 : m%4!=2)continue; }
        if(c.mode==2 && m%4!=2)continue;
        
        bool ok=true; for(const auto& t:smalltabs)if(!t.accept(j,k,i)){ok=false;break;}
        E w=Z(j)*u[i]+Z(k)*u[i+1];
        if(ok)for(const auto& t:us)if(!t.valid(w)){ok=false;break;}
        if(!ok){++short137::skipped;}else partner_cf(c,m,w,L,r);
      }
    }
  }
}
I ceilDiv(I a,I b){assert(a>=0&&b>0);return (a+b-1)/b;}
void go(const mpz_class& H,I lo,I hi){
  std::vector<uint8_t> sq(hi+1,1);
  for(I p=3;p*p<=hi;p+=2)for(I n=p*p;n<=hi;n+=p*p)sq[n]=0;
  for(T=0;T<=1;T++) {
    I s=T?1:4;
    for(I a=1;3*a*a<=s*hi;a++)for(I x=0;2*x+T<=a;x++){
      I D=(2*x+T)*(2*x+T);
      for(I c=std::max(a,ceilDiv(s*lo+D,4*a));(4*a*c-D)<=s*hi;c++){
        B=(4*a*c-D)/s;Q=a*c-x*x-T*x;
        if(B<lo||B>hi||!(B&1)||!sq[B]||(!T && B%4!=1))continue;
        if(std::gcd(a,std::gcd(2*x+T,c))!=1)continue;
        mpz_class b3=powG(mpz_class(B),3);
        if(b3*b3>H)continue;
        ++stats.forms;
        E g{x,1};
        auto L=reduce(build(a,g,3));
        auto S=reduce(build(a,bar(g),2));
        for(int mode=0;mode<3;mode++){
          if((mode==0)!=(!T) || (mode==2&&B%8!=7))continue;
          ++modeForms[mode];
          mpz_class cap=H/b3+1, lim;
          if(mode==1)lim=cap/4;else lim=4*cap;
          Context ctx{mode,mode==1?1:4,powZ(a,6),lim,H};
          I root=rootG(lim,5);
          if(mode!=0)shortside(ctx,L,S,root,3); // Mode 0, long r=3 covered by missing-low.
          shortside(ctx,S,L,root,2);
        }
      }
    }
  }
}
int main(int argc,char** argv){
  assert(argc==2 || argc==4);
  int bits=std::stoi(argv[1]);assert(1<=bits&&bits<=132);
  auto start=std::chrono::steady_clock::now();
  mpz_class H=mpz_class(1)<<bits; I maxb=rootG(H,6);
  I lo=1,hi=maxb;if(argc==4){lo=std::stoll(argv[2]);hi=std::min<I>(maxb,std::stoll(argv[3]));}
  assert(1<=lo&&lo<=hi);
  go(H,lo,hi);
  auto t=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
  std::cout<<"done "<<bits<<' '<<lo<<' '<<hi<<' '<<stats.forms<<' '<<stats.sm<<' '<<stats.tree<<' '<<stats.raw<<' '<<stats.hits<<' '<<t<<"\n";
  for(int k=0;k<3;k++)std::cout<<"mode "<<k<<' '<<modeForms[k]<<' '<<modeShort[k]<<' '<<modeHit[k]<<"\n";
}

