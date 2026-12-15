// C++20: c++ -std=c++20 -O3 verify.cpp -o verify && ./verify
// With an argument, e.g. ./verify traces.txt, saves all witness sequences.
// Vertex 5*x+y means (x,y); source 12 = (2,2), target 0 = (0,0).
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;

constexpr int S=12, N=1<<23;
int bit_of[25], adj[25][4], dist0[25];
unsigned char cost[N];
using Move=pair<int,int>;
vector<Move> path;
unordered_set<string> visited;

// This is only a witness generator. Its pruning need not be justified.
bool search(string& a) {
    if (a[0]) return true;
    if (!visited.insert(a).second) return false;
    for (int v=1;v<25;v++) if (a[v]>=2)
        for (int w:adj[v]) if (dist0[w]<=dist0[v]) {
            a[v]-=2; ++a[w]; path.emplace_back(v,w);
            if (search(a)) return true;
            path.pop_back(); --a[w]; a[v]+=2;
        }
    return false;
}

// Propagate a verified witness to all supersets of its singleton support.
void mark(int m, int h) {
    if (cost[m]<=h) return;
    cost[m]=h;
    for (int z=(N-1)^m;z;z&=z-1) mark(m|(z&-z),h);
}

int main(int argc, char** argv) {
    ofstream out;
    if (argc>1) { out.open(argv[1]); if (!out) return 2; }
    int bit=1;
    for (int i=0;i<25;i++) {
        if (i!=S && i!=0) { bit_of[i]=bit; bit*=2; }
        int x=i/5, y=i%5;
        dist0[i]=min(x,5-x)+min(y,5-y);
        adj[i][0]=5*x+(y+1)%5; adj[i][1]=5*x+(y+4)%5;
        adj[i][2]=(i+5)%25; adj[i][3]=(i+20)%25;
    }
    for (auto& row:adj)
        stable_sort(begin(row),end(row),[](int x,int y){return dist0[x]<dist0[y];});
    fill(cost,cost+N,255);
    int total=0, traces=0;
    for (int h=15;h>=3;h-=2) {
        int n=0, nw=0;
        for (int m=0;m<N;m++) {
            if (popcount(unsigned(m))!=24-h) continue;
            n++;
            if (cost[m]<=h) continue;
            string a(25,0);
            a[S]=h;
            for (int i=1;i<25;i++) if (m&bit_of[i]) a[i]=1;
            path.clear(); visited.clear();
            if (!search(a)) { cerr<<"No witness: "<<h<<" "<<m<<'\n'; return 1; }

            // Derive the least initial resources needed for this exact trace.
            int delta[25]={}, need[25]={};
            for (auto [v,w]:path) {
                if (v<0||v>=25||w<0||w>=25) return 1;
                int dx=abs(v/5-w/5), dy=abs(v%5-w%5);
                if (min(dx,5-dx)+min(dy,5-dy)!=1) return 1;
                delta[v]-=2; need[v]=max(need[v],-delta[v]); delta[w]++;
            }
            if (need[0]!=0 || delta[0]<1 || need[S]>h) return 1;
            int mask=0;
            for (int i=1;i<25;i++) if (i!=S && need[i]) {
                if (need[i]!=1 || !(m&bit_of[i])) return 1;
                mask|=bit_of[i];
            }
            if (argc>1) {
                for (auto [v,w]:path) out<<v<<' '<<w<<' ';
                out<<'\n';
            }
            mark(mask,need[S]); nw++;
        }
        total+=n; traces+=nw;
        cout<<"H="<<h<<" configurations="<<n<<" new traces="<<nw<<endl;
    }
    cout<<"Verified "<<total<<" configurations with "<<traces<<" traces."<<endl;
}

