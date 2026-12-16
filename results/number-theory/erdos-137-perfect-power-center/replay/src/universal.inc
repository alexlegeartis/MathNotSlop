// Family-wise necessary prime-power sieve, only for p>=5 and p not dividing a.
// Requires short137::pp, short137::mod and native CF include.
// No numerical approximations enter this prefilter.
namespace universal137 {
struct V{int x,y;bool operator<(const V& o)const{return x!=o.x?x<o.x:y<o.y;}
  bool operator==(const V& o)const{return x==o.x&&y==o.y;}};
V mul(V u,V v,int D,int m){return {(u.x*v.x+D*u.y*v.y)%m,(u.x*v.y+u.y*v.x)%m};}
V pow(V u,int r,int D,int m){V t{1,0};while(r--)t=mul(t,u,D,m);return t;}
int nrm(V u,int D,int m){return short137::mod(Z(u.x)*u.x-Z(D)*u.y*u.y,m);}
int nonres(int p){
  std::vector<bool> sq(p);for(int x=1;x<p;x++)sq[x*x%p]=true;
  for(int x=2;x<p;x++)if(!sq[x])return x;
  assert(false);return 0;
}
struct UTable{int p,r,D,mode;std::vector<uint8_t> ok;};
std::vector<UTable> tables;
const std::vector<uint8_t>& build(int p,int r,int D,int mode){
  for(const auto& t:tables)if(t.p==p&&t.r==r&&t.D==D&&t.mode==mode)return t.ok;
  int m=p*p,d=5-r, inv4=1;while((inv4*4)%m!=1)++inv4;
  int target=mode?1:4;
  std::vector<uint8_t> allowedN(m,0),allowedM(m,0),ok(p*p,0);
  int B3=short137::pp(short137::mod(-D,m),3,m);
  for(int t=0;t<m;t++){
    int N=((t*t%m)*B3)%m;
    if(((N-1)%p!=0||N==1)&&((N+1)%p!=0||N==m-1))allowedN[N]=1;
  }
  for(int M=0;M<m;M++){
    int N=short137::mod(mode?4*M-1:inv4*M-1,m);
    allowedM[M]=allowedN[N];
  }
  std::vector<V> longpow;longpow.reserve(m*m);
  for(int x=0;x<m;x++)for(int y=0;y<m;y++){
    if(x%p==0&&y%p==0)continue;
    V poww=pow({x,y},r,D,m);
    V minus{short137::mod(-poww.x,m),short137::mod(-poww.y,m)};
    if(minus<poww)poww=minus;
    longpow.push_back(poww);
  }
  std::sort(longpow.begin(),longpow.end());
  longpow.erase(std::unique(longpow.begin(),longpow.end()),longpow.end());
  struct L{V v;int n;};std::vector<L> list;list.reserve(longpow.size());
  for(V w:longpow)list.push_back({w,nrm(w,D,m)});
  for(int x=0;x<p;x++)for(int y=0;y<p;y++){
    if(x==0&&y==0)continue;
    int xx=short137::mod(-x,p),yy=short137::mod(-y,p);
    if(x>xx||(x==xx&&y>yy))continue;
    V s=pow({x,y},d,D,m);int ns=nrm(s,D,m);
    for(const L& w:list){
      if(!allowedM[(ns*w.n)%m])continue;
      int trace=(2*(s.x*w.v.x+D*s.y*w.v.y))%m;
      if(trace!=target%m&&trace!=short137::mod(-target,m))continue;
      ok[x*p+y]=ok[xx*p+yy]=1;break;
    }
  }
  tables.push_back({p,r,D,mode,std::move(ok)});
  return tables.back().ok;
}
struct Plan{
  int p,D,yscale,xshift;std::vector<uint8_t> ok;
  bool valid(E v) const{
    int y=short137::mod(v.y,p),x=(short137::mod(v.x,p)+xshift*y)%p;
    return ok[x*p+(y*yscale)%p];
  }
};
Plan plan(int p,int r,int mode){
  int m=p*p, e=(B%p==0),u=short137::mod(-B/(e?p:1),p);
  int g=nonres(p),D=(e?p:1);bool square=false;
  for(int a=1;a<p;a++)if(a*a%p==u){square=true;break;}
  if(!square)D*=g;
  int Rt=1;for(;Rt<m;Rt++)if((Z(Rt)*Rt*D+B)%m==0)break;assert(Rt<m);
  int half=(p+1)/2;
  return {p,D,((T?half:1)*Rt)%p,T?half:0,build(p,r,D,mode==1)};
}
uint64_t reject=0;
}

