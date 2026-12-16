// A necessary-condition sieve for the odd-centre product problem.
// Include after partner_cf() and before shortside() in a COPY of the solver.
// Sieve p prime with modulus p^2; no assumption of invertibility of a modulo p.
namespace short137 {
int mod(Z a,int m){int r=int(a%m);return r<0?r+m:r;}
int pp(int x,int e,int m){int q=1;while(e--)q=(q*x)%m;return q;}
struct Lrow {int normpower;std::array<int,4> vec;};
struct Table{
  int p,m;std::vector<uint8_t> ok;
  bool accept(I a,I b,int sector) const{
    I x,y;
    if(sector==0){x=a+b;y=b;}
    else if(sector==1){x=a;y=a+b;}
    else{x=-b;y=a;}
    return ok[mod(x,m)*m+mod(y,m)];
  }
};
Table buildtable(const Context& c,const Lattice& S,const Lattice& L,int r,int p){
  int m=p*p, inv4=1;while((inv4*4)%m!=1)++inv4;
  Table table{p,m,std::vector<uint8_t>(m*m,0)};
  uint8_t allowed[256]={};assert(m<=256);
  int B3=pp(mod(B,m),3,m),d=5-r;
  for(int a=0;a<m;a++){
    int n=(((a*a)%m)*B3)%m;
    bool op=(n-1)%p!=0||n==1;
    bool plus=(n+1)%p!=0||n==m-1;
    if(op&&plus)allowed[n]=1;
  }
  int permitted[256]={};
  for(int M=0;M<m;M++){
    int n=c.mode==1?mod(4*M-1,m):mod(inv4*M-1,m);
    permitted[M]=allowed[n];
  }
  std::array<std::array<int,4>,4> tensor{};
  for(int i=0;i<=d;i++)for(int j=0;j<=r;j++){
    E s=mul(powE(S.u,d-i),powE(S.v,i));
    E l=mul(powE(L.u,r-j),powE(L.v,j));
    Z cf=tr(mul(s,l));assert(cf%c.den6==0);
    tensor[i][j]=mod((cf/c.den6)*choose[d][i]*choose[r][j],m);
  }
  int l0=mod(q(L.u,L.den),m),l1=mod(twiceDot(L.u,L.v,L.den),m),l2=mod(q(L.v,L.den),m);
  std::vector<Lrow> ls;ls.reserve(m*m);
  for(int x=0;x<m;x++)for(int y=0;y<m;y++){
    if(x%p==0&&y%p==0)continue;
    Lrow a{pp((l0*x*x+l1*x*y+l2*y*y)%m,r,m),{}};
    for(int j=0;j<=r;j++)a.vec[j]=pp(x,r-j,m)*pp(y,j,m)%m;
    // ±(x,y) always produces the same |trace| set and normalized norm.
    if(x>mod(-x,m)||(x==mod(-x,m)&&y>mod(-y,m)))continue;
    ls.push_back(a);
  }
  int s0=mod(q(S.u,S.den),m),s1=mod(twiceDot(S.u,S.v,S.den),m),s2=mod(q(S.v,S.den),m);
  int yess=0;
  for(int x=0;x<m;x++)for(int y=0;y<m;y++){
    if(x%p==0&&y%p==0)continue;
    int X=mod(-x,m),Y=mod(-y,m);
    if(x>X||(x==X&&y>Y))continue;
    int sn=pp((s0*x*x+s1*x*y+s2*y*y)%m,d,m);
    std::array<int,4> cf{}; for(int i=0;i<=d;i++){
      int v=pp(x,d-i,m)*pp(y,i,m)%m;
      for(int j=0;j<=r;j++)cf[j]+=v*tensor[i][j];
    }
    for(int j=0;j<=r;j++)cf[j]%=m;
    for(const Lrow& l:ls){
      if(!permitted[(sn*l.normpower)%m])continue;
      int x0=0;for(int k=0;k<=r;k++)x0+=cf[k]*l.vec[k];
      x0%=m;
      if(x0!=c.target%m&&x0!=mod(-c.target,m))continue;
      table.ok[x*m+y]=table.ok[X*m+Y]=1;++yess;break;
    }
  }
  return table;
}
uint64_t skipped=0;
}

