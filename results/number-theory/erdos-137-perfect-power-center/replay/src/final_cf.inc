// Independent exact partner search for the existing private Erdős #137 enumerator.
// Insert after the original partner() definition and before shortside().
// Keep partner() unchanged as the fallback for s<32 and optional baseline replay.
// Add #include <cmath> before this include. Replace only the call to partner()
// in shortside() by partner_cf(). Preserve original worker binary and files.
namespace exact_cf137 {
using PZ=std::vector<mpz_class>;
using PQ=std::vector<mpq_class>;
struct Bracket {mpq_class lo, hi;};
mpz_class signed_big(Z x) {return x>=0 ? big(x) : -big(-x);}
mpz_class absG(const mpz_class& x){return x>=0?x:-x;}
template<class T> void trim(std::vector<T>& p){while(!p.empty() && p.back()==0)p.pop_back();}
int sgnG(const mpz_class& x){return mpz_sgn(x.get_mpz_t());}
int sgnQ(const mpq_class& x){return mpq_sgn(x.get_mpq_t());}
mpq_class makeq(mpz_class a, const mpz_class& b){mpq_class x(a,b);x.canonicalize();return x;}
mpq_class eval(const PQ& p,const mpq_class& x){
  mpq_class y=0;
  for(int j=int(p.size())-1;j>=0;j--)y=y*x+p[j];
  return y;
}
bool rational_zero(const PZ& p,const mpq_class& x){
  mpz_class s=p.back(), d=1,n=x.get_num(),b=x.get_den();
  for(int i=int(p.size())-2;i>=0;i--){d*=b;s=s*n+p[i]*d;}
  return s==0;
}
int dyad_sign(const PZ& p,int64_t v,unsigned h){
  mpz_class s=p.back(),d=1,a=signed_big(v);
  for(int i=int(p.size())-2;i>=0;i--){
    mpz_mul_2exp(d.get_mpz_t(),d.get_mpz_t(),h);
    s=s*a+p[i]*d;
  }
  return sgnG(s);
}
std::vector<PQ> sturm(const PZ& f){
  PQ a,f1; for(const auto& x:f)a.emplace_back(x);
  for(size_t i=1;i<f.size();i++)f1.emplace_back(f[i]*static_cast<unsigned long>(i));
  std::vector<PQ> S{a,f1};
  while(!S.back().empty()){
    PQ r=S[S.size()-2];const PQ& g=S.back();
    while(r.size()>=g.size()){
      mpq_class v=r.back()/g.back();size_t k=r.size()-g.size();
      for(size_t j=0;j<g.size();j++)r[k+j]-=v*g[j];
      trim(r);
    }
    for(auto& x:r)x=-x;
    if(r.empty())break;
    S.push_back(std::move(r));
  }
  assert(S.back().size()==1);  // simple roots, proved by the complex trace form
  return S;
}
int one_sided_sign(PQ f,const mpq_class& x,int side){
  int so=1;
  for(;;){
    auto y=eval(f,x);if(y!=0)return sgnQ(y)*so;
    assert(f.size()>1);
    for(size_t j=1;j<f.size();j++)f[j-1]=f[j]*static_cast<unsigned long>(j);
    f.pop_back();so*=side;
  }
}
int variation(const std::vector<PQ>& S,const mpq_class& x,int side){
  int z=0,old=0;
  for(const PQ& p:S){
    int s=one_sided_sign(p,x,side);
    if(old && s!=old)++z;
    old=s;
  }
  return z;
}
std::vector<Bracket> sturm_brackets(const PZ& f,const mpz_class& Dbnd){
  auto S=sturm(f);
  // Exact Cauchy bound, strictly beyond every finite root.
  mpz_class H=2, lead=absG(f.back());
  for(size_t j=0;j+1<f.size();j++){
    mpz_class a=2+(absG(f[j])+lead-1)/lead;
    if(a>H)H=a;
  }
  mpq_class lo(-H),hi(H), width=makeq(1,8*Dbnd*Dbnd);
  int vl=variation(S,lo,1),vr=variation(S,hi,-1);
  assert(vl-vr==int(f.size())-1);
  struct R{mpq_class lo,hi;int vl,vr;};
  std::vector<R> pending{{lo,hi,vl,vr}};std::vector<Bracket> ans;
  while(!pending.empty()){
    R a=std::move(pending.back());pending.pop_back();
    int ct=a.vl-a.vr;assert(ct>=0);if(!ct)continue;
    // When either endpoint is itself a root already emitted elsewhere, the
    // isolated open-interval root is still in this closed bracket.
    if(ct==1 && a.hi-a.lo<width){ans.push_back({a.lo,a.hi});continue;}
    mpq_class mid=(a.lo+a.hi)/2;
    bool hitmid=rational_zero(f,mid);
    int vm=variation(S,mid,-1),vp=hitmid?variation(S,mid,1):vm;
    if(hitmid){assert(vm-vp==1);ans.push_back({mid,mid});}
    if(a.vl>vm)pending.push_back({a.lo,mid,a.vl,vm});
    if(vp>a.vr)pending.push_back({mid,a.hi,vp,a.vr});
  }
  assert(ans.size()+1==f.size());
  return ans;
}
struct XY{long double x,y;};
XY embed(E a) {
  long double im=std::sqrt(static_cast<long double>(4*Q-T*T))/2;
  return {static_cast<long double>(a.x)+static_cast<long double>(T)*static_cast<long double>(a.y)/2,
          static_cast<long double>(a.y)*im};
}
long double cr(XY a,XY b){return a.x*b.y-a.y*b.x;}
std::vector<Bracket> brackets(const PZ& f,const mpz_class& D, E C, E u,E v,int r){
  mpz_class h0=32*D*D;
  size_t h=mpz_sizeinbase(h0.get_mpz_t(),2);
  if(f.size()==size_t(r+1) && h<62){
    XY a=embed(C),l=embed(u),rr=embed(v);
    auto pi=std::acos(-1.0L),pa=std::atan2(a.y,a.x);
    struct B{int64_t lo,hi;};std::vector<B> bx;
    bool good=true;
    for(int k=0;k<r;k++){
      auto th=(pi/2-pa+k*pi)/r;
      XY dir{std::cos(th),std::sin(th)};
      long double x=cr(l,dir)/cr(dir,rr);
      long double scaled=std::ldexp(x,int(h));
      if(!std::isfinite(scaled)||std::fabs(scaled)>std::ldexp(1.0L,60)){good=false;break;}
      int64_t c=static_cast<int64_t>(std::floor(scaled));
      int64_t jl=c-2,jh=c+2;
      int sl=dyad_sign(f,jl,h),sh=dyad_sign(f,jh,h);
      // Two distinct exact root endpoints are left to the fallback.
      if(sl==0 && sh==0){good=false;break;}
      if(sl==0)jh=jl;
      else if(sh==0)jl=jh;
      else if(sl==sh){good=false;break;}
      bx.push_back({jl,jh});
    }
    if(good && bx.size()==size_t(r)){
      std::sort(bx.begin(),bx.end(),[](const B& a,const B& b){return a.lo<b.lo;});
      for(size_t j=1;j<bx.size();j++)if(bx[j-1].hi>=bx[j].lo)good=false;
      if(good){
        mpz_class pow2=mpz_class(1)<<h;std::vector<Bracket> ans;
        for(const auto& y:bx)ans.push_back({makeq(signed_big(y.lo),pow2),makeq(signed_big(y.hi),pow2)});
        return ans;  // r disjoint exact sign/root brackets, degree r
      }
    }
  }
  return sturm_brackets(f,D);
}
std::vector<mpz_class> cf(mpq_class x){
  mpz_class n=x.get_num(),d=x.get_den(); std::vector<mpz_class> a;
  while(d){
    mpz_class q,r;mpz_fdiv_qr(q.get_mpz_t(),r.get_mpz_t(),n.get_mpz_t(),d.get_mpz_t());
    a.push_back(q);n=d;d=r;
  }
  return a;
}
template<class Emit> void convergents(const std::vector<mpz_class>& a,const mpz_class& D,Emit emit){
  mpz_class p0=0,p1=1,q0=1,q1=0;
  for(const auto& v:a){
    mpz_class p=v*p1+p0,q=v*q1+q0;
    assert(q>0);
    if(q>D)break;
    emit(p,q);p0=p1;q0=q1;p1=p;q1=q;
  }
}
Z signed_small(const mpz_class& x){return x>=0?small(x):-small(-x);}
uint64_t fast_hits=0, slow_roots=0, exact_sign_fallback=0;
Z sqrtZ(Z n){
  assert(n>=0);
  Z v=Z(std::sqrt(static_cast<long double>(n)));
  while(v*v>n)--v;
  while((v+1)*(v+1)<=n)++v;
  return v;
}
unsigned zbits(U x){
  uint64_t b=uint64_t(x>>64);
  if(b)return 128-__builtin_clzll(b);
  uint64_t a=uint64_t(x);
  return a?64-__builtin_clzll(a):0;
}
unsigned hbits(Z D){return zbits(U(64)*U(D)*U(D));}
// Directed integer Horner. All arithmetic is checked for overflow; GMP
// is used only when the interval straddles zero or an operation overflows.
int interval_sign(const F& f,int d,int64_t a,unsigned h){
  static_assert((-3 >> 1)==-2,"arithmetic right shift required");
  Z L=f[d], U0=f[d],den=Z(1)<<h,mask=den-1;bool good=true;
  for(int i=d-1;i>=0;i--){
    Z l,u;
    if(__builtin_mul_overflow(a>=0?L:U0,Z(a),&l)||
       __builtin_mul_overflow(a>=0?U0:L,Z(a),&u)){good=false;break;}
    Z lo=l>>h,hi=(u>>h)+((u&mask)!=0);
    if(__builtin_add_overflow(lo,f[i],&L)||__builtin_add_overflow(hi,f[i],&U0)){good=false;break;}
  }
  if(good){if(L>0)return 1;if(U0<0)return -1;if(L==0 && U0==0)return 0;}
  ++exact_sign_fallback;
  PZ g; for(int i=0;i<=d;i++)g.push_back(signed_big(f[i]));
  return dyad_sign(g,a,h);
}
struct NativeBracket{int64_t lo,hi;};
template<class XY0> bool native_brackets(const F& f,int d,unsigned h,XY l,XY rr,
              const std::array<XY0,3>& dirs,int r,std::array<NativeBracket,3>& out){
  if(h>=61)return false;
  int n=0;
  for(int k=0;k<r;k++){
    const auto& q=dirs[k];
    long double cx=l.x*q.y-l.y*q.x,cy=q.x*rr.y-q.y*rr.x;
    long double scaled=std::ldexp(cx/cy,int(h));
    if(!std::isfinite(scaled)||std::fabs(scaled)>std::ldexp(1.0L,59)){
      if(d==r-1)continue;
      return false;
    }
    int64_t c0=static_cast<int64_t>(std::floor(scaled)),low=c0-4,high=c0+4;
    int sl=interval_sign(f,d,low,h),sh=interval_sign(f,d,high,h);
    if(sl==0 && sh==0)return false;
    if(sl==0)high=low;else if(sh==0)low=high;else if(sl==sh){
      if(d==r-1)continue;
      return false;
    }
    assert(n<3);out[n++]={low,high};
  }
  if(n!=d)return false;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
    if(!(out[i].hi<out[j].lo||out[j].hi<out[i].lo))return false;
  return true;
}
// Accept both finite CF expansions. The alternate one differs only by
// the extra penultimate convergent (last minus preceding canonical).
template<class Emit> void native_cf(int64_t n,int64_t den,Z D,Emit emit){
  int64_t p0=0,p1=1,q0=1,q1=0;
  while(den){
    int64_t a=n/den,rem=n%den;
    if(rem<0){--a;rem+=den;}
    Z p=Z(a)*p1+p0,q=Z(a)*q1+q0;
    assert(q>0 && p>=INT64_MIN && p<=INT64_MAX && q<=INT64_MAX);
    if(q<=D)emit(p,q);
    if(rem==0){
      Z p_alt=p-p1,q_alt=q-q1;
      if(q_alt>0 && q_alt<=D)emit(p_alt,q_alt);
      break;
    }
    if(q>D)break;
    p0=p1;q0=q1;p1=int64_t(p);q1=int64_t(q);
    n=den;den=rem;
  }
}

}
void partner_cf(const Context& c,uint64_t s,E sm,const Lattice& land,int r){
  using namespace exact_cf137;
  if(s<32) return partner(c,s,sm,land,r);
  ++stats.sm;++modeShort[c.mode];
  mpz_class fac=powG(big(s),5-r);
  Long j{c,r,s,fac,rootG(c.limit/fac,r)};
  if(!j.stop)return;
  E C=powE(sm,5-r);
  auto trace=[&](E w){
    Z z=tr(mul(C,powE(w,r)));assert(z%c.den6==0);return z/c.den6;
  };
  Z qU=q(land.u,land.den),qV=q(land.v,land.den);
  if(qU<=j.stop)hit(j,trace(land.u),qU);
  if(qV<=j.stop)hit(j,trace(land.v),qV);
  Z JU=sqrtZ(4*j.stop/(3*qU)), JV=sqrtZ(4*j.stop/(3*qV));
  if(!JU||!JV)return;
  unsigned hU=hbits(JU),hV=hbits(JV);
  XY C0=embed(C), u0=embed(land.u), v0=embed(land.v);
  std::array<XY,3> dirs{};
  if(hU>45||hV>45){
    constexpr long double pi=3.141592653589793238462643383279502884L;
    auto pa=std::atan2(C0.y,C0.x);
    for(int k=0;k<r;k++){
      auto th=(pi/2-pa+k*pi)/r;dirs[k]={std::cos(th),std::sin(th)};
    }
  }else{
    constexpr double pi=3.141592653589793238462643383279502884;
    auto pa=std::atan2(double(C0.y),double(C0.x));
    for(int k=0;k<r;k++){
      auto th=(pi/2-pa+k*pi)/r;dirs[k]={std::cos(th),std::sin(th)};
    }
  }
  F terms{};
  for(int h=0;h<=r;h++){
    Z z=tr(mul(C,mul(powE(land.u,r-h),powE(land.v,h))));
    assert(z%c.den6==0);terms[h]=(z/c.den6)*choose[r][h];
  }
  for(int sw=0;sw<2;sw++){
    E u=sw?land.v:land.u,v=sw?land.u:land.v;
    Z nu=sw?qV:qU,nv=sw?qU:qV, J=sw?JV:JU,K=sw?JU:JV;
    unsigned h=sw?hV:hU;
    F f=terms;
    if(sw)std::reverse(f.begin(),f.begin()+r+1);
    int d=r;while(d>=0&&!f[d])--d;
    assert(d>=r-1);
    std::vector<std::pair<Z,Z>> cand;
    auto test=[&](Z p,Z q0){
      if(p==0||absZ(p)>K)return;
      Z phys_u=q0*q0*nu,phys_v=p*p*nv;
      if(phys_u<phys_v||(sw&&phys_u==phys_v))return;
      cand.push_back({p,q0});
    };
    std::array<NativeBracket,3> bx{};
    if(native_brackets(f,d,h,sw?v0:u0,sw?u0:v0,dirs,r,bx)){
      ++fast_hits;int64_t den=int64_t(1)<<(h+1);
      Z shortRoot=sqrtZ(Z(s));
      for(int k=0;k<d;k++){
        Z mid=Z(bx[k].lo)+bx[k].hi,diam=Z(bx[k].hi)-bx[k].lo;
        auto near=[&](Z p,Z q0){
          // Conservative necessary angular-distance bound, including
          // the full certified bracket width in the same numerator scale.
          Z diff=absZ(mid*q0-p*den)-diam*q0;
          Z bound=r==3?Z(4*c.target)*den/Z(s)/q0/q0
                       :Z(c.target)*den/Z(s)/shortRoot/q0;
          if(diff<=bound)test(p,q0);
        };
        native_cf(int64_t(mid),den,J,near);
      }
    }else{
      ++slow_roots;PZ fp;for(int j1=0;j1<=d;j1++)fp.push_back(signed_big(f[j1]));
      mpz_class Jp=big(J),Kp=big(K);
      auto roots=sturm_brackets(fp,Jp);
      auto testBig=[&](const mpz_class& p,const mpz_class& q0){
        if(absG(p)<=Kp) test(signed_small(p),signed_small(q0));
      };
      for(const auto& a:roots){
        auto vcf=cf((a.lo+a.hi)/2);assert(!vcf.empty());
        convergents(vcf,Jp,testBig);--vcf.back();vcf.push_back(1);
        convergents(vcf,Jp,testBig);
      }
    }
    std::sort(cand.begin(),cand.end());cand.erase(std::unique(cand.begin(),cand.end()),cand.end());
    for(const auto& x:cand){
      E w=x.second*u+x.first*v;
      Z nw=q(w,land.den);if(nw>j.stop)continue;
      ++stats.tree;hit(j,trace(w),nw);
    }
  }
}

