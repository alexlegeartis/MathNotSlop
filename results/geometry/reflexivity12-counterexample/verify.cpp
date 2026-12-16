#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
using std::array;
long long X[12]={-15,15,-3,-5,-5,-12,-13,-14,-15,15,-7,9};
long long Y[12]={-15,15,-2,6,14,-5,6,1,15,-15,-8,8};
int S[12][12][12]; bool cross[12][12][12][12];
int main() {
  __int128 low=(__int128)1<<100;
  for(int i=0;i<12;++i) for(int j=0;j<12;++j) for(int k=0;k<12;++k){
     if(i==j||j==k||i==k)continue;
     __int128 z=(__int128)(X[j]-X[i])*(Y[k]-Y[i])-(__int128)(Y[j]-Y[i])*(X[k]-X[i]);
     if(!z) {std::fprintf(stderr,"collinear %d %d %d\n",i,j,k);return 2;}
     S[i][j][k]=z>0?1:-1; if(z<0)z=-z;if(z<low)low=z;
  }
  const int hull[4]={0,9,1,8};
  for(int i=0;i<4;++i)for(int k=0;k<12;++k){
    int a=hull[i], b=hull[(i+1)%4];if(k!=a&&k!=b&&S[a][b][k]!=1)return 3;
  }
  for(int a=0;a<12;++a)for(int b=0;b<12;++b)for(int c=0;c<12;++c)for(int d=0;d<12;++d)
    cross[a][b][c][d]=S[a][b][c]*S[a][b][d]==-1&&S[c][d][a]*S[c][d][b]==-1;
  array<int,12> P={0,1,2,3,4,5,6,7,8,9,10,11}, besttour{};
  long long complete=0, simple_oriented=0, simple=0, less4=0; int best=12; long long hist[13]={};
  do {
    ++complete;
    int refs=0;for(int i=0;i<12;++i)refs+=(S[P[i]][P[(i+1)%12]][P[(i+2)%12]]==-1);
    bool ok=true;for(int i=0;i<12&&ok;++i)for(int j=i+2;j<12;++j){
      if(i==0&&j==11)continue;
      if(cross[P[i]][P[(i+1)%12]][P[j]][P[(j+1)%12]]){ok=false;break;}
    }
    if(!ok)continue;
    ++simple_oriented;
    long long area2=0;
    for(int i=0;i<12;++i){const int a=P[i],b=P[(i+1)%12];area2+=X[a]*Y[b]-Y[a]*X[b];}
    if(area2==0)return 4;
    if(area2<0)continue;
    ++simple; ++hist[refs];
    if(refs<4)++less4;
    if(refs<best){best=refs;besttour=P;}
  }while(std::next_permutation(P.begin()+1,P.end()));
  std::printf("min determinant abs=%lld, cycles=%lld, simple oriented=%lld, simple CCW=%lld, <4=%lld, min=%d\n",(long long)low,complete,simple_oriented,simple,less4,best);
  for(int i=0;i<=12;++i)if(hist[i])std::printf("reflex=%d count=%lld\n",i,hist[i]);
  std::printf("best cycle=[");for(int i=0;i<12;++i)std::printf("%s%d",i?",":"",besttour[i]);std::printf("]\n");
  return !(complete==39916800&&simple_oriented==24374&&simple==12187&&best==4&&less4==0);
}
