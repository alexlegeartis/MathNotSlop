// Exact finite certificate for the three- and four-point five-term bound.
// Build: g++ -O3 -std=c++17 verify.cpp -o verify && ./verify
// Uses the signed 128-bit integer extension of GCC/Clang.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

using Row = std::array<int,4>;
using Table = std::array<Row,5>;
using Tables = std::set<Table>;
using namespace std;

static void require(bool b, const char* msg) {
    if (!b) throw runtime_error(msg);
}
static int weight(const Row& r) { return 4-count(r.begin(),r.end(),0); }
static bool lessrow(const Row& x,const Row& y) {
    return weight(x)!=weight(y) ? weight(x)<weight(y) : x<y;
}

// First enumeration: sorted rows of nonnegative compositions of d.
namespace first {
int d;
Table table;
vector<Row> pool;
Tables found;

bool least() {
    Row perm{0,1,2,3};
    while (next_permutation(perm.begin(),perm.end())) {
        Table t;
        for (int i=0;i<5;i++)
            for (int j=0;j<4;j++) t[i][j]=table[i][perm[j]];
        sort(t.begin(),t.end(),lessrow);
        if (t<table) return false;
    }
    return true;
}

bool admissible(int k) {
    const Row& r=table[k];
    for (int i=0;i<k;i++) {
        Row common;
        int pair=0;
        for (int j=0;j<4;j++) {
            common[j]=min(table[i][j],r[j]);
            pair+=common[j];
        }
        if (pair>6) return false;
        for (int l=0;l<i;l++) {
            int triple=0;
            for (int j=0;j<4;j++) triple+=min(common[j],table[l][j]);
            if (triple>2) return false;
        }
    }
    const int remaining=4-k;
    int holes=0,loss=0;
    for (int j=0;j<4;j++) {
        int positive=0,seen=0;
        for (int i=0;i<=k;i++) if (table[i][j]>0) {
            positive++;
            int bit=1<<table[i][j];
            loss+=(seen&bit)!=0;
            seen|=bit;
        }
        if (positive>3) return false;
        holes+=3-positive;
        loss+=max(0,3-positive-remaining);
    }
    // Each further row has at least weight(r) positive entries.
    return loss<=12-d && holes>=remaining*weight(r) && holes<=4*remaining+12-d;
}

void dfs(int k,int begin) {
    if (k==5) {
        if (least()) found.insert(table);
        return;
    }
    for (int cur=begin;cur<int(pool.size());cur++) {
        table[k]=pool[cur];
        if (k==0 && !is_sorted(table[0].begin(),table[0].end())) continue;
        if (admissible(k)) dfs(k+1,cur+1);
    }
}

Tables generate(int degree) {
    d=degree; pool.clear(); found.clear();
    for (int a=0;a<=d;a++)
        for (int b=0;b<=d-a;b++)
            for (int c=0;c<=d-a-b;c++) pool.push_back({a,b,c,d-a-b-c});
    sort(pool.begin(),pool.end(),lessrow);
    dfs(0,0);
    return std::move(found);
}
} // namespace first

// Independent enumeration: generate zero-incidence patterns first. Give
// each row of each pattern strictly positive weights summing to d.
namespace second {
using Pattern = array<int,4>;
Pattern canonical_pattern(Pattern a) {
    Pattern best{32,32,32,32};
    array<int,5> perm{0,1,2,3,4};
    do {
        Pattern b{};
        for (int k=0;k<4;k++)
            for (int i=0;i<5;i++)
                if (a[k]&(1<<i)) b[k]|=1<<perm[i];
        sort(b.begin(),b.end());
        best=min(best,b);
    } while (next_permutation(perm.begin(),perm.end()));
    return best;
}

Table canonical(const Table& a) {
    Table best{};
    best[0][0]=100;
    for (int x=0;x<4;x++) for (int y=0;y<4;y++) if (x!=y)
        for (int z=0;z<4;z++) if (z!=x && z!=y) {
            Table b;
            for (int i=0;i<5;i++)
                b[i]={a[i][x],a[i][y],a[i][z],a[i][6-x-y-z]};
            sort(b.begin(),b.end(),[](Row u,Row v){
                return make_pair(-count(u.begin(),u.end(),0),u)
                     < make_pair(-count(v.begin(),v.end(),0),v);
            });
            best=min(best,b);
        }
    return best;
}

int d;
vector<Row> bymask[16];
array<int,5> masks;
Table t;
Tables answer;

void fill_rows(int k) {
    if (k==5) {
        // The slack test: at least d distinct positive column values in
        // total, counting values independently in different columns.
        int total=0;
        for (int j=0;j<4;j++) {
            unsigned values=0;
            for (const Row& r:t) if (r[j]) values|=1u<<r[j];
            total+=__builtin_popcount(values);
        }
        if (total>=d) answer.insert(canonical(t));
        return;
    }
    for (const Row& r:bymask[masks[k]]) {
        if (k && masks[k]==masks[k-1] && !(t[k-1]<r)) continue;
        bool accept=true;
        for (int i=0;i<k && accept;i++) {
            int distance=0;
            for (int j=0;j<4;j++) distance+=abs(r[j]-t[i][j]);
            if (distance<2*(d-6)) accept=false;
            for (int l=0;l<i && accept;l++) {
                int g=0;
                for (int j=0;j<4;j++) g+=min({r[j],t[i][j],t[l][j]});
                if (g>2) accept=false;
            }
        }
        if (accept) { t[k]=r; fill_rows(k+1); }
    }
}

Tables generate(int degree) {
    d=degree; answer.clear();
    for (auto& v:bymask) v.clear();
    for (int a=0;a<=d;a++) for (int b=0;b<=d;b++)
        for (int c=0;c<=d;c++) for (int w=0;w<=d;w++) if (a+b+c+w==d) {
            int mask=(a>0)+2*(b>0)+4*(c>0)+8*(w>0);
            bymask[mask].push_back({a,b,c,w});
        }
    vector<int> three,two;
    for (int m=0;m<32;m++) {
        if (__builtin_popcount(m)==3) three.push_back(m);
        if (__builtin_popcount(m)==2) two.push_back(m);
    }
    vector<int> last=three;
    if (d==11) last.insert(last.end(),two.begin(),two.end());
    set<Pattern> patterns;
    for (int x:three) for (int y:three) if (x<=y)
        for (int z:three) if (y<=z) for (int w:last) {
            if ((x|y|z|w)==31) patterns.insert(canonical_pattern({x,y,z,w}));
        }
    for (auto p:patterns) {
        masks.fill(0);
        for (int k=0;k<4;k++) for (int i=0;i<5;i++)
            if (p[k]&(1<<i)) masks[i]|=1<<k;
        sort(masks.begin(),masks.end(),[](int a,int b){
            return make_pair(bymask[a].size(),a)<make_pair(bymask[b].size(),b);
        });
        fill_rows(0);
    }
    cout<<"  incidence patterns: "<<patterns.size()<<"\n";
    return std::move(answer);
}
} // namespace second

// Wronskian test: exact integer coefficients and reduction at a
// prime with a protected leading coefficient.
namespace exact {
using Z=__int128_t;
struct Poly {
    Z c[11]={};
    int degree() const { int i=10;while(i>=0 && !c[i])--i;return i; }
};
int binom(int a,int b) {
    if (b>a) return 0;
    int x=1;
    for (int j=1;j<=b;j++) x=x*(a+1-j)/j;
    return x;
}
Z power(int a,int k) {
    Z v=1;
    for (int i=0;i<k;i++) v*=a;
    return v;
}

Poly determinant(const Table& table,int t) {
    Poly jets[5][5];
    for (int i=0;i<5;i++) for (int j=0;j<=4;j++) {
        Poly& f=jets[i][j];
        // j-th divided derivative times [t(t-1)(t-L)]^j / F_i
        auto [a,b,c,infty]=table[i];
        for (int u=0;u<=j;u++) for (int v=0;v<=j-u;v++) {
            int w=j-u-v;
            Z factor=Z(binom(a,u))*binom(b,v)*binom(c,w)*power(t,j-u)*power(t-1,j-v);
            for (int s=0;s<=j-w;s++)
                f.c[s]+=factor*binom(j-w,s)*power(t,j-w-s)*(s%2?-1:1);
        }
    }
    Poly dp[32]; dp[0].c[0]=1;
    // Laplace expansion along the final row of each minor.
    for (int mask=1;mask<32;mask++) {
        int j=__builtin_popcount(mask)-1, sign=1;
        for (int i=4;i>=0;i--) if ((mask>>i)&1) {
            auto &f=jets[i][j], &minor=dp[mask^(1<<i)];
            for (int a=0;a<=j;a++) for (int b=0;b<=j*(j-1)/2;b++)
                dp[mask].c[a+b]+=sign*f.c[a]*minor.c[b];
            sign=-sign;
        }
    }
    return dp[31];
}

void strip(Poly& f) {
    if (f.degree()<0) return;
    while (!f.c[0]) {
        for (int i=0;i<10;i++) f.c[i]=f.c[i+1];
        f.c[10]=0;
    }
    for (;;) {
        Z s=0; for (auto a:f.c) s+=a;
        if (s) return;
        for (int i=9;i>=0;i--) f.c[i]+=f.c[i+1];
        for (int i=0;i<10;i++) f.c[i]=f.c[i+1];
        f.c[10]=0;
    }
}
constexpr int P=1000000007;
struct Fin {
    int c[11]={};
    int degree()const {int i=10;while(i>=0 && c[i]==0)--i;return i;}
};
Fin reducep(const Poly& a) {
    Fin f;
    for (int i=0;i<=10;i++) f.c[i]=(a.c[i]%P+P)%P;
    return f;
}
Fin gcdp(Fin a, Fin b) {
    while (b.degree()>=0) {
        int n=b.degree();
        for (int m=a.degree();m>=n;m=a.degree()) {
            int aa=a.c[m],bb=b.c[n];
            for (int j=0;j<=m;j++)
                a.c[j]=(1LL*a.c[j]*bb-(j<m-n?0LL:1LL*b.c[j+n-m]*aa))%P;
        }
        swap(a,b);
    }
    return a;
}

int test(const Table& t) {
    Fin g;bool preserved=false;int k=0;
    for (int z:{-1,2,-2}) {
        Poly f=determinant(t,z);strip(f);
        Fin r=reducep(f);
        preserved|=(f.degree()>=0 && r.degree()==f.degree());
        g=gcdp(g,r);k++;
        if (g.degree()==0 && preserved) return k;
    }
    throw runtime_error("unresolved exact determinant");
}
} // namespace exact

// Three marked points: every rank computation below is also valid over Q.
// All minors have size <=5 and absolute value <= 5!*20^5 < P.
namespace three {
using Vec=array<int,7>;
vector<Vec> forms;
int rank(array<Vec,5> A,int omit) {
    if (omit>=0) A[omit].fill(0);
    int r=0;
    for (int j=0;j<7 && r<5;j++) {
        int i=r;
        while(i<5 && !A[i][j]) ++i;
        if(i==5) continue;
        swap(A[i],A[r]);
        for(int l=r+1;l<5;l++) if(A[l][j]) {
            int a=A[l][j];
            for (int k=j;k<7;k++)
                A[l][k]=(1LL*A[r][j]*A[l][k]-1LL*a*A[r][k])%exact::P;
        }
        r++;
    }
    return r;
}
int tested=0,primitive=0;
array<Vec,5> picked;
void dfs(int k,int begin) {
    if(k==5) {
        ++tested;
        // Exclude a common factor t, t-1 or a common zero at infinity.
        bool at0=false, at1=false, atInfinity=false;
        for(auto v:picked) {
            int f1=0;for(auto coeff:v)f1+=coeff;
            at0|=(v[0]!=0);at1|=(f1!=0);atInfinity|=(v[6]!=0);
        }
        if(!at0 || !at1 || !atInfinity) return;
        ++primitive;
        if(rank(picked,-1)==5) return;
        for(int i=0;i<5;i++) if(rank(picked,i)<4) return;
        throw runtime_error("unresolved three-point circuit");
    }
    for(int i=begin;i<=int(forms.size())-(5-k);i++) {
        picked[k]=forms[i];
        dfs(k+1,i+1);
    }
}
void run() {
    // t^a(t-1)^b, the missing 6-a-b powers are at infinity.
    for(int a=0;a<=6;a++) for(int b=0;b<=6-a;b++) {
        Vec v{};
        for(int j=0;j<=b;j++) v[a+j]=exact::binom(b,j)*((b-j)%2?-1:1);
        forms.push_back(v);
    }
    dfs(0,0);
    require(tested==98280,"three-point coverage");
    cout<<"degree 6: "<<tested<<" subsets, "<<primitive<<" primitive, no primitive five-term circuit\n";
}
} // namespace three
int main() {
    for(int n=2;1LL*n*n<=exact::P;n++)
        require(exact::P%n!=0,"modulus composite");
    three::run();
    for (int d:{11,12}) {
        auto a=first::generate(d);
        auto b=second::generate(d);
        cout<<"degree "<<d<<": "<<a.size()<<", "<<b.size()<<endl;
        require(a==b,"independent pattern mismatch");
        require(a.size()==size_t(d==11?103376:29180),"unexpected orbit count");
        int count[4]={};
        for(auto& t:a)count[exact::test(t)]++;
        cout<<"excluded after 1,2,3: "<<count[1]<<" "<<count[2]<<" "<<count[3]<<endl;
    }
}

