#include <vector>
#include <algorithm>
#include <array>
#include <iostream>
#include <cassert>
#include <cstdint>
using I=uint32_t;using U=uint64_t;
constexpr I lim=100000001;
int log2floor(I p) { assert(p); return 31-__builtin_clz(p); }
int main(){
 std::vector<bool> prime(lim+1,true);prime[0]=prime[1]=false;
 for(I p=2;U(p)*p<=lim;++p) if(prime[p])for(I s=p*p;s<=lim;s+=p)prime[s]=false;
 std::vector<I> ps; for(I p=2;p<=lim;++p)if(prime[p])ps.push_back(p);
 size_t a=0,b=0; U left=0,pairs=0,maxl=0,maxn=0;
 for(I l=2;l<=lim;++l){
   while(a<ps.size()&&2*ps[a]<=l)++a;
   while(b<ps.size()&&ps[b]<=l)++b;
   assert(a<b);
   const I p=ps[a], e=log2floor(p), mcap=2*p-1,d=mcap-l;
   if(d==0)continue;
   I ncap=2*l-1;
   I t=(e+2)*d/e+1;
   if(t<=b-a)ncap=std::min(ncap,2*ps[a+t-1]-1);
   if(ncap<l+2)continue;
   const I eb=log2floor(ncap)+1;
   if(U(e)*(b-a)>U(eb)*(ncap-l)+2)continue;
   ++left;maxl=l;maxn=std::max<U>(maxn,ncap);
   for(I m=l+1;m<=mcap&&m<ncap;++m)pairs+=ncap-m;
   std::cout<<l<<' '<<mcap<<' '<<ncap<<'\n';
 }
 std::cerr<<"done "<<lim<<' '<<left<<' '<<pairs<<' '<<maxl<<' '<<maxn<<'\n';
}
