#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
using namespace std;
using i=long long;
using W=__int128_t;
array<array<i,3>,30>P={{{{0,0,1}},
{{0,1,3000001}},
{{-58240,1,3761942}},
{{-228538,1,5989973}},
{{-229303,1,6000001}},
{{-231963,1,1}},
{{-249217,1,67403}},
{{-286491,1,232152}},
{{-295053,1,246623}},
{{-330329,1,53354}},
{{-331844,1,44972}},
{{-382374,1,302490}},
{{-387718,1,305875}},
{{-667961,1,877225}},
{{-669118,1,879173}},
{{-670371,1,1928959}},
{{-801551,1,1719380}},
{{-806954,1,1753421}},
{{-808059,1,1768978}},
{{-899515,1,2349455}},
{{-899896,1,2351003}},
{{-902183,1,2368081}},
{{-917187,1,2462210}},
{{-917282,1,2463692}},
{{-945820,1,2671644}},
{{-975416,1,2839466}},
{{-975431,1,2840046}},
{{-981498,1,2879738}},
{{-998066,1,2987647}},
{{-1000000,1,3000001}}}};
int D[30][30][30]; int idx[7]; long C=0,T=0;
void check(){
  int h[15],m=0;
  for(int a:idx){
    while(m>=2&&D[h[m-2]][h[m-1]][a]<0)m--;
    h[m++]=a;
  }
  int top=m;
  for(int q=5;q>=0;q--){
    int a=idx[q];
    while(m>top&&D[h[m-2]][h[m-1]][a]<0)m--;
    h[m++]=a;
  }
  if(m!=8)return;
  C++;
  unsigned mask=0;
  for(int a:idx)mask|=1u<<a;
  for(int x=0;x<30;x++)if(!(mask>>x&1)){
    int j=0;
    while(j<7&&D[h[j]][h[j+1]][x]>0)j++;
    if(j==7){T++;return;}
  }
}
void sets(int a,int j){if(j==7){check();return;}for(;a<30-(6-j);a++){idx[j]=a;sets(a+1,j+1);}}
int main(){
  sort(P.begin(),P.end(),[](auto a,auto b){W z=W(a[0])*b[2]-W(b[0])*a[2];return z?z<0:W(a[1])*b[2]<W(b[1])*a[2];});
  for(int a=0;a<30;a++)for(int b=0;b<30;b++)for(int c=0;c<30;c++)if(a!=b&&a!=c&&b!=c){
    auto x=P[a],y=P[b],z=P[c];
    W u=W(x[0])*(W(y[1])*z[2]-W(y[2])*z[1])-W(x[1])*(W(y[0])*z[2]-W(y[2])*z[0])+W(x[2])*(W(y[0])*z[1]-W(y[1])*z[0]);
    assert(u); D[a][b][c]=(u>0?1:-1);
  }
  sets(0,0);cout<<C<<" convex; "<<T<<" nonempty\n";assert(C==232778&&T==C);
}
