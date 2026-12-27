# A compact linear-space linear-time middle-levels Gray code
Independent prize-first discrete lane, 2026-12-26. Complete constructive result; C++17 compiled and independently verified for n=1 through 10. No contact or award claim.

**Original prize source:** Arturo Merino, Ondřej Mička, Torsten Mütze, *On a Combinatorial Generation Problem of Knuth*, arXiv:2007.07164, SIAM J. Comput. 51(3) (2022), 379–423, §1.4 p3 (PDF p4) https://wrap.warwick.ac.uk/id/eprint/160574/1/WRAP-On-a-combinatorial-generation-problem-Knuth-2021.pdf#page=4 . Exact source offers 2^5 EUR (32 euros) for a simple efficient algorithm implementable with at most 4000 ASCII characters of C++ code, either for the ordinary middle levels problem or Knuth's stronger cyclic symmetry variant. We address only the ordinary alternative. Mütze's updated survey, EJC DS26 (2023/2024), p33 problem P24 repeats the offer expressly and says a simple algorithm remained open, https://www.combinatorics.org/ojs/index.php/eljc/article/download/ds26/pdf/#page=33. Current author-maintained https://combos.org/middle lists older two algorithms (MN20 and MMM22), as well as Mütze 2024 book proof, no compact prize acceptance listed. Present availability and AI eligibility not reconfirmed; no payout claim, no correspondence. Source does not impose constant-time per flipped coordinate; previous solution does achieve constant time, ours O(n) per generated bitstring (including printing). Actual threshold is code length, ours 2138 ASCII chars including comments/headers/main, no code golf, no nonstandard libraries. Ordinary mathematical answer; compiler and independent mathematical checks completed.

## Theorem
For all n≥1, there is a uniform Hamilton cycle generator for the graph whose vertices are length M=2n+1 binary words of weight n or n+1, with edges given by single-bit flips. It uses O(n) storage, O(n) time per printed word and O(n) initialization. The standalone C++17 source below is 2138 ASCII characters, measured on the exact text including final newline. No preprocessing of all vertices or trees and no exponential memory. Standard finite machine address-size limitations only. No claim for stronger symmetric problem.

## Background: Mütze’s 2024 book proof
We start with established construction and gluing lemma from Mütze, *A Book Proof of the Middle Levels Theorem*, Combinatorica 44 (2024), 205–208, https://tmuetze.de/papers/book.pdf pp1–2. Let D_n be Dyck words of length 2n, bits 1 up and 0 down. Every middle vertex is uniquely (x,b,s), meaning cyclic right shift s of x followed by b, x∈D_n, b∈{0,1}, 0≤s<M (standard cyclic lemma, as used in the book proof). Dyck x=1u0v uniquely by first return; tree rotation r(x)=u1v0 corresponds to moving the root to the next corner in its plane-tree contour. The inverse writes x=u1v0 by the last nonempty primitive factor, r^{-1}(x)=1u0v. Cycle factor permutation f sends (x,0,s)→(r(x),1,s+1 mod M), (x,1,s)→(x,0,s). Both f and inverse change one bit. Every plane tree produces exactly one factor cycle because r-orbit size divides 2n and is coprime to M; this cycles through all shifts.

A pullable word x=110u0v with u,v Dyck has first root-to-child-to-leaf path. Pull p(x)=101u0v moves that leaf one edge nearer the root, retaining plane cyclic order elsewhere. For y=(x,0,0), z=(p(x),0,0), the six vertices in cyclic order are
(y,f(y),f^6(y),f^5(y),z,f(z)).
The book proof verifies these form a 6-cycle and that symmetric difference with the two factor cycles merges them if distinct. The corresponding removed pairs are (y,f(y)), (f^6(y),f^5(y)), (z,f(z)), and added pairs are (f(y),f^6(y)), (f^5(y),z), (f(z),y). This is also directly checkable from displayed bitstrings in source Fig.4. The protected segment y,f(y),…,f^6(y) and z,f(z) is disjoint for distinct pullable x: for n≥2 each f^i(y), i=0..6, has unique (b,s)=(i mod2,ceil(i/2)), so collisions can only arise at equal i. Injectivity of f implies equality of x. The z and f(z) entries share the slots i=0,1, and cross collisions are excluded by 101 versus 110 prefixes; p is injective. For n=1 no pulls exist. Mütze’s argument proves any spanning tree of the plane-tree graph using one such pull for each edge gives a Hamilton cycle. For completeness process any tree edge order that keeps merging distinct components: each switch's five-edge protected chain segment a=f(y)→…→b=f^5(y) remains intact due disjointness; removing the two boundary edges splits that component into precisely this path and its complementary c-to-y path, c=f^6(y). Removing z–f(z) opens the other component into one path. Adding the three indicated edges connects all three paths into one cycle. Thus no orientation problem under multiple switches.

## New ingredient: an implicit canonical spanning tree
Book proof does not specify a locally recognizable canonical spanning tree or compact streaming algorithm. Define the Wiener index W(T) as the sum of graph distances over unordered pairs of vertices of the unrooted tree. Let N=n+1. For a contour corner of a plane tree, let the first two contour steps be a→b→c, c a leaf, c≠a. Removing edge ab, let S be the component containing b and write s=|S|. Call the corner eligible if 2s≤N. At such a corner the rooted Dyck word is pullable, and pulling c from b to a decreases W by N−2s+1≥1. Indeed, distances not involving c do not change; distances from c to the N−s vertices on a's side decrease by 1, those to s−1 other vertices on b's side increase by 1.

Every nonstar tree has an eligible corner. Choose any centroid v, i.e. every component off v contains at most N/2 vertices. (Existence standard: repeatedly move into a component >N/2 until none remains.) As T is not a star, there is a leaf of maximal distance d≥2 from v. Let b be its parent and a its grandparent toward v. All children of b away from v are leaves, since otherwise there would be a leaf at greater distance. Choose the root corner of a just before visiting b. The next step from b goes to the first child c in the cyclic order after the edge ba, which is a leaf. The component on b's side lies in a centroid branch, hence size ≤N/2. For a star no eligible corner exists: only two-edge paths have a leaf as starting point and the branch on b's side has N−1 vertices, exceeding N/2 if N≥3; N=2 has no two-step path with c≠a.

To canonically select one eligible pull per nonstar plane tree, encode each of its 2n oriented contour steps i by the integer d_i+N(1−e_i), where d_i is degree of its starting vertex and e_i=1 iff corner eligible. The cyclic sequence is intrinsic to the plane tree: changing root corner rotates it. Eligible entries are <N and all other entries ≥N; the lexicographically smallest cyclic rotation therefore begins at an eligible corner whenever any exists. If multiple corners attain the same minimal sequence, their rooted Dyck words are identical. In fact their sequences of starting degrees are identical (reduce labels modulo N), and the starting-degree sequence determines the rooted plane tree: first degree is root's number of ordered children, at the beginning of each newly visited child its degree minus one is its number of children, and recursively these counts determine the whole depth-first traversal, consuming return steps in their prescribed order. This reconstructs x uniquely. Hence exactly one Dyck word x of each nonstar plane tree is chosen, even with automorphisms. The code checks whether the current labeling equals its least cyclic rotation via Booth's standard linear-time minimum-rotation comparison. It does not choose a representative vertex of an automorphism orbit or rely on arbitrary input labels.

The directed plane-tree graph with edge from each nonstar tree to its selected pull has strict decreasing integer W and unique outgoing edge at every nonstar, none at star. All paths thus reach star. There is exactly one edge per nonstar and all vertices are connected to star, so its underlying graph is a spanning tree (no duplicate undirected edges, since W drops). This is the precise new way to choose the book-proof gluing operations locally.

## Local generation and complexity
The C++ code maintains current and preceding vertex as triples (x,b,s), starting at the valid (1^n0^n,0,0). Given a triple t, its two old neighbors are f(t) and f^{-1}(t), computed with first/last return in O(n). A changed vertex is either y,f(y),f^5(y),f^6(y),z,f(z). The integer h=2s−b identifies the possible position in the protected segment or z pair; check 0≤h≤6 and compute q=f^{-h}(t), only a constant number of inverse steps. In either case q=(candidate,0,0). If its word begins 101, it represents z rather than y, so swap its second and third bits to recover x and require h≤1. Otherwise a 110-prefix is necessary. Test chosen(x) by the canonical contour condition. If chosen, compute the six endpoints and replace the old partner by the new partner according to their cyclic order. This modifies exactly the selected switches of the spanning tree. The first/last pair tests and explicit endpoint equality ensure h=2,3,4 do not modify any protected interior vertices.

chosen(x) builds the parent array and subtree sizes by depth-first traversal of the Dyck word; each step records its start and end vertex, and the number of departures from a vertex is its degree. For each contour corner the code derives s as subtree size of b if b is the child of a, or N minus subtree size of a if moving up to the parent b. The next end c is found cyclically. These computations and label formation cost O(n). Booth's two-candidate comparison discards at least the common-prefix-length+1 start positions of the lexicographically larger candidate, and thus finds a minimal rotation in O(n). Comparing the original sequence with that rotation (rather than demanding index zero) handles periodic symmetry exactly. Only a constant number of words and O(n) integer arrays are live. All string operations on words are O(n), including printing; each neighbor lookup and full step therefore costs O(n), storage O(n). Initialization constructs one triple and calls adj once in O(n). The main loop chooses either actual neighbor as predecessor and repeatedly takes the neighbor different from the predecessor; since the graph is a single simple Hamilton cycle, this lists each vertex once and stops on returning to start.

## Standalone C++17 (2138 ASCII chars)
```cpp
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
```

## Verification and priority
Independent Python translation replayed exactly the same r/f formulas, contour arrays, Booth algorithm (also compared its result to exhaustive minimum for each distinct pullable word as a *diagnostic only*, not in C++), neighbor reconstruction and previous-vertex traversal for n=1..9. For every generated word it checked uniqueness, each step including cycle closing differs in exactly one coordinate, predecessor is an actual neighbor, and the number of words is exactly 2*binomial(2n+1,n). Counts: 6,20,70,252,924,3432,12870,48620,184756. Python translation used a cache/seen set to verify, not in C++. The initial attempt to compile in a read-only workspace was superseded by the independent checks below. All math is exact irrespective of finite diagnostics.

Existing Mütze 2016, Gregor–Mütze–Nummenpalo 2018, Mütze–Nummenpalo 2020 constant-time, Merino–Mička–Mütze 2022 symmetric algorithm, and Mütze 2024 book proof explicitly credited. We claim no new existence theorem, no constant-time generation, no cyclic block symmetry. Contribution is simple implicit spanning-tree selection and complete short C++ implementation satisfying the original ordinary alternative's explicit size threshold, subject to sponsor's judgment of simplicity/efficiency/current terms. Targeted searches for 4000 ASCII middle-levels code, Wiener/centroid pull and recent successor rules found no equivalent compact solution. Main blob 7fc51347b5aa30bf1d8663df6d9819a9eeac45cc exact zero and direct LTS 93,887 / VibeMathed 1,546 exact regex 2007.07164|middle.levels.{0,80}(Gray|algorithm|Mütze|Mutze)|Merino.{0,60}Micka zero. Gate completed during derivation and before freeze; not all external archives directly retrieved. No firstness or payout claim.

## Independent root verification
Root mathematically verified primary §1.4 and survey P24, book-proof gluing and canonical contour argument. Root extracted exact 2138-byte ASCII program, compiled g++ -std=c++17 -Wall -Wextra -pedantic -O2 and independently verified n=1..10 all words, exact weight, distinctness, adjacency and wrap, last layer 705432. Only a harmless misleading-indentation warning at `if(i==j)++j;h=0;`; the code is preserved exactly, and h=0 is intentionally unconditional. This supersedes the earlier local read-only compiler blocker. No award adjudication.


Independent Codex rechecked the identical standalone C++17 file on 27 December 2026, compiling and validating 956,382 generated words across n=1 through 10, including every closing edge. The original size limit and ordinary-problem scope are unchanged.
