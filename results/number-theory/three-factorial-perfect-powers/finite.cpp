#include <algorithm>
#include <iostream>
#include <fstream>
#include <vector>
#include <cstdint>
#include <cassert>
using I=uint32_t;using U=uint64_t;
int main(){
 std::ifstream in("band.tsv");
 std::vector<bool> isprime(71066,true);isprime[0]=isprime[1]=false;
 for(I p=2;p*p<isprime.size();++p)if(isprime[p])for(I a=p*p;a<isprime.size();a+=p)isprime[a]=false;
 std::vector<I> primes;for(I p=2;p<isprime.size();++p)if(isprime[p])primes.push_back(p);
 I l,mcap,ncap;U seen=0,steps=0,first=0,survive=0;
 while(in>>l>>mcap>>ncap){
  assert(ncap<isprime.size()&&mcap<isprime.size()&&l<ncap);
  ++seen;
  auto beg=std::upper_bound(primes.begin(),primes.end(),l/2), end=std::upper_bound(primes.begin(),primes.end(),l);
  assert(beg!=end);
  std::vector<std::pair<I,I>> cand;
  auto residues=[&](I p){std::vector<I> f(ncap-l+1);f[0]=1;for(I k=l+1;k<=ncap;++k)f[k-l]=U(f[k-l-1])*k%p;return f;};
  {
   I p=*beg;auto f=residues(p);
   for(I m=l+1;m<=mcap&&m<ncap;++m)
    for(I n=m+1;n<=ncap;++n){
     ++steps;
     I x=f[m-l]+f[n-l]+1;
     if(x==p||x==2*p) cand.emplace_back(n,m);
    }
  }
  first+=cand.size();
  for(auto it=beg+1;it!=end&&!cand.empty();++it){
   I p=*it;auto f=residues(p);
   cand.erase(std::remove_if(cand.begin(),cand.end(),[&](auto nm){
    I x=f[nm.first-l]+f[nm.second-l]+1;return x!=p&&x!=2*p;
   }),cand.end());
  }
  for(auto [n,m]:cand){++survive;std::cout<<n<<' '<<m<<' '<<l<<'\n';}
 }
 assert(in.eof());
 std::cerr<<"done "<<seen<<' '<<steps<<' '<<first<<' '<<survive<<'\n';
}
