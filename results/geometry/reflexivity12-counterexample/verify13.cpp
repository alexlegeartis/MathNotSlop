#include <array>
#include <algorithm>
#include <cstdint>
#include <cstdio>
using namespace std;
constexpr int n=13;
struct Pt { int64_t x,y; };
const array<Pt,n>P={{{-15,-15},{15,15},{-3,-2},{-5,6},{-5,14},{-12,-5},{-13,6},{-14,1},{-15,15},{15,-15},{-7,-8},{9,8},{-18,-14}}};
bool C[n][n][n][n]; int S[n][n][n],ord[n];
int64_t nodes=0,checked=0,bad=0;
int64_t det(int i,int j,int k){
 return (P[j].x-P[i].x)*(P[k].y-P[i].y)-(P[j].y-P[i].y)*(P[k].x-P[i].x);
}
int64_t area2(const int *x){int64_t a=0;for(int j=0;j<n;j++){Pt p=P[x[j]],q=P[x[(j+1)%n]];a+=p.x*q.y-p.y*q.x;}return a;}
void extend(int d,unsigned bag,int reflex){
 ++nodes;
 if(d==n){
   const int a=ord[n-1],b=ord[0];
   for(int i=1;i<n-2;i++)if(C[a][b][ord[i]][ord[i+1]])return;
   const int r=reflex+(S[ord[n-2]][a][b]<0)+(S[a][b][ord[1]]<0);
   if(area2(ord)>0){++checked;if(r<=3)++bad;}return;
 }
 const int a=ord[d-1];
 for(int b=1;b<n;b++)if((bag&(1u<<b))==0){
   int r=reflex;if(d>=2)r+=S[ord[d-2]][a][b]<0;
   if(r>3)continue;
   bool ok=true;
   for(int i=0;i<d-2;i++)if(C[a][b][ord[i]][ord[i+1]]){ok=false;break;}
   if(ok){ord[d]=b;extend(d+1,bag|(1u<<b),r);}
 }
}
int main(){
 int64_t m=999999;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++){
   if(i==j||j==k||i==k)continue;
   int64_t d=det(i,j,k);if(d==0)return 2;
   S[i][j][k]=d>0?1:-1; m=min(m,d<0?-d:d);
 }
 for(int a=0;a<n;a++)for(int b=0;b<n;b++)for(int c=0;c<n;c++)for(int d=0;d<n;d++)
   C[a][b][c][d]=S[a][b][c]*S[a][b][d]==-1&&S[c][d][a]*S[c][d][b]==-1;
 const int opt[n]={0,2,3,5,4,11,10,9,1,8,12,6,7};
 int count=0;
 for(int i=0;i<n;i++){
   count+=S[opt[(i+n-1)%n]][opt[i]][opt[(i+1)%n]]<0;
   for(int j=i+2;j<n;j++)if(!(i==0&&j==n-1)&&C[opt[i]][opt[(i+1)%n]][opt[j]][opt[(j+1)%n]])return 3;
 }
 if(count!=4||area2(opt)<=0)return 4;
 extend(1,1u,0);
 printf("min_det=%lld nodes=%lld CCW_completed_before_final_two_turns=%lld at_most_three=%lld witness_area2=%lld witness_reflex=%d\n",(long long)m,(long long)nodes,(long long)checked,(long long)bad,(long long)area2(opt),count);
 return bad?1:0;
}
