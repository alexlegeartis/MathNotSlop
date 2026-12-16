#include <cstdint>
#include <iostream>
#include <vector>
#include <cassert>
#include <numeric>
#include <set>
#include <gmpxx.h>
using I=uint32_t;using U=uint64_t;
constexpr I cutoff=100000000;
std::vector<uint8_t> flags(cutoff+1,3);
I c3=0,c2=0;
template<I p> void pass(){
  for(I i=2;U(i)*i<=p;++i) assert(p%i);
  assert(p>cutoff&&p%3==1);
  std::vector<bool> sq(p),cube(p);
  sq[0]=cube[0]=true;
  if(c2)for(I i=1;i<=(p-1)/2;++i)sq[U(i)*i%p]=true;
  if(c3)for(I i=1;i<p;++i)cube[U(U(i)*i%p)*i%p]=true;
  I f=1,b3=0,b2=0;
  for(I n=1;n<=cutoff;++n){
    f=U(f)*n%p;
    auto &z=flags[n];
    if(z&1){I t=f+8;t-=p*(t>=p);if(!cube[t])z^=1;else ++b3;}
    if(z&2){I t=f+144;t-=p*(t>=p);if(!sq[t])z^=2;else ++b2;}
  }
  c3=b3;c2=b2;std::cout<<p<<' '<<c3<<' '<<c2<<'\n'<<std::flush;
}
int main(){
 mpz_class f=1;
 for(I n=1;n<=36;n++){
  f*=n;mpz_class a=f+8,b=f+144,r;
  if(n>=6&&mpz_root(r.get_mpz_t(),a.get_mpz_t(),3)) std::cout<<"cube "<<n<<' '<<r<<'\n';
  if(n>=9&&mpz_root(r.get_mpz_t(),b.get_mpz_t(),2)) std::cout<<"square "<<n<<' '<<r<<'\n';
 }
 for(I n=0;n<=36;n++)flags[n]=0;
 c3=c2=cutoff-36;
 #include "primes.inc"
 if(c3||c2) for(I n=37;n<=cutoff;n++)if(flags[n])std::cout<<"retained "<<n<<' '<<unsigned(flags[n])<<'\n';
 std::cout<<"done "<<c3<<' '<<c2<<'\n';
 return c3||c2;
}
