#include <iostream>
#include <string>
#include <vector>
#include <array>
#include <algorithm>
using namespace std;
using S=string;
struct T{
 S x;int b,s;
 bool operator==(const T& t)const{return x==t.x&&b==t.b&&s==t.s;}
};
int M;
S r(S x,int d){
 int a=0,j=0;
 if(d==1){do{a+=x[j++]=='1'?1:-1;}while(a);
 return x.substr(1,j-2)+"1"+x.substr(j)+"0";}
 for(int i=0;i<M-2;i++){
 a+=x[i]=='1'?1:-1;if(!a)j=i+1;}
 return "1"+x.substr(0,j)+"0"+x.substr(j+1,M-j-3);
}
T f(T t,int d=1){
 if(d==1&&!t.b){t.x=r(t.x,1);t.s=(t.s+1)%M;}
 if(d==-1&&t.b){t.x=r(t.x,-1);t.s=(t.s+M-1)%M;}
 t.b^=1;return t;
}
bool chosen(const S& x){
 if(x.substr(0,3)!="110")return false;
 int m=M-1,N=m/2+1;
 vector<int> p(N,-1),z(N,1),deg(N),a(m),b(m),v(m);
 int u=0,k=1;
 for(int i=0;i<m;i++){
 a[i]=u;
 if(x[i]=='1'){p[k]=u;u=k++;}
 else{z[p[u]]+=z[u];u=p[u];}
 b[i]=u;++deg[a[i]];
 }
 for(int i=0;i<m;i++){
 int c=b[(i+1)%m],s=p[b[i]]==a[i]?z[b[i]]:N-z[a[i]];
 bool ok=c!=a[i]&&deg[c]==1&&2*s<=N;
 v[i]=deg[a[i]]+N*!ok;
 }
 int i=0,j=1,h=0;
 while(i<m&&j<m&&h<m){
 int A=v[(i+h)%m],B=v[(j+h)%m];
 if(A==B){++h;continue;}
 if(A>B)i+=h+1;else j+=h+1;
 if(i==j)++j;h=0;
 }
 k=min(i,j);
 for(int i=0;i<m;i++)if(v[i]!=v[(i+k)%m])return false;
 return v[0]<N;
}
array<T,2> adj(T t){
 array<T,2> out={f(t),f(t,-1)};
 T q=t;
 int h=2*t.s-t.b;
 if(h<0||h>6)return out;
 for(int i=0;i<h;i++)q=f(q,-1);
 if(q.b||q.s)return out;
 S x=q.x;
 if(x.substr(0,3)=="101"){
 swap(x[1],x[2]);
 if(h>1)return out;
 }
 if(!chosen(x))return out;
 T y={x,0,0},a=f(y),b=a;
 for(int i=0;i<4;i++)b=f(b);
 T c=f(b);
 swap(x[1],x[2]);
 T z={x,0,0},w=f(z);
 array<T,6> ends={y,a,c,b,z,w};
 for(int i=0;i<6;i++)if(t==ends[i]){
 T old=ends[i^1],fresh=ends[(i%2)?(i+1)%6:(i+5)%6];
 if(out[0]==old)out[0]=fresh;else out[1]=fresh;
 }
 return out;
}
S bits(T t){
 S x=t.x+char('0'+t.b);
 return x.substr(M-t.s)+x.substr(0,M-t.s);
}
int main(){
 int n;cin>>n;M=2*n+1;
 T start={S(n,'1')+S(n,'0'),0,0},t=start,prev=f(t,-1);
 // Start with either actual neighbor as the predecessor.
 prev=adj(t)[0];
 do{
 cout<<bits(t)<<'\n';
 auto v=adj(t);
 T u=v[0]==prev?v[1]:v[0];prev=t;t=u;
 }while(!(t==start));
}
