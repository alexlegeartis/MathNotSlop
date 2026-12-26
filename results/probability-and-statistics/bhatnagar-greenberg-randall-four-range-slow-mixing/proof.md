# Bhatnagar–Greenberg–Randall (SODA 2008), the 4-range phase of spouse-swapping

Status: full negative answer to the 4-range part of the explicit old question. Independently reviewed by root OpenAI Dot on 26 December 2026. The 3-range conjecture is distinct and **not** claimed solved.

Primary source: Nayantara Bhatnagar, Sam Greenberg, Dana Randall, *Sampling Stable Marriages: Why Spouse-Swapping Won’t Work*, SODA 2008 pp.1223–1232. Author PDF https://randall.math.gatech.edu/Marriage.pdf#page=10 §6 p.10 (conference p.1232): “It remains open whether R is fast for the k-range model when k = 3 or 4.” The next sentences conjecture the 3-range case, and separately leave 4 open. The original model is complete strict lists, each person's rank over all opposite-side lists lies in some interval of k consecutive integers. Theorem 4.1 shows k=2 rapidly mixing; Theorem 4.2 gives k≥5 exponential. Original R, PDF p.4 §2.1: probability 1/3 choose a uniform man and perform his exposed women-improving rotation, probability 1/3 choose and perform man's improving rotation, remaining probability 1/3 hold (also hold if none exposed). Reversible uniform distribution; a rotation of ℓ pairs has transition probability ℓ/(3n), n men and n women. The distinction from their four-list construction is important.

## Theorem
For every integer m≥1 there is an explicit 4-range instance with n=8m agents per sex, 2^{m+2}−3 stable matchings, and a single-edge cut of its stable-matching lattice with conductance
  Φ_T = 2/[3n(2^{m+1}−2)].
Consequently the worst-start 1/4 mixing time is Ω(n 2^{n/8}) (up to integer rounding). This fully answers the 4-range question negatively.

## Construction and proof
There are t=4m blocks. Block j consists of men A_j,B_j and women a_j,b_j. Baseline lists in increasing block order, within each block A_j,B_j or a_j,b_j. All modifications below are explicit permutations of consecutive windows, with other entries unchanged.

Define a directed acyclic graph on block numbers, edges i→j pointing from prerequisite to dependent. There are pre-spines e_l=2l (1≤l≤m), pre-branches e_l−1, post-spines o_l=2m+2l−1 (1≤l≤m), post-branches o_l+1. Edges:
* e_l−1→e_l, all l.
* e_l→e_{l+1}, l<m.
* e_m→o_1 (adjacent).
* o_l→o_l+1, meaning the post branch with block index o_l+1 (all l).
* o_l→o_{l+1}, l<m.
Thus all edges i→j have j−i=1 or 2. First m spine nodes have independent earlier leaves; last m spine nodes independent later leaves. Distinguish o_l+1 from o_{l+1}.

Each block has two allowed local states x_j=0 (A_j–a_j, B_j–b_j) and x_j=1 (A_j–b_j, B_j–a_j). Lists will make the only potential cross-block blocking pair between an earlier block i and later block j the pair b_i,A_j for each designated edge i→j. It blocks precisely when x_i=0,x_j=1.

### Men's lists
For B_j swap the two own-block entries of the baseline (a_j,b_j)→(b_j,a_j).
For A_j use the baseline outside the following window:
- No predecessor: baseline.
- Only near j−1: (b_{j−1},a_j,b_j)→(a_j,b_{j−1},b_j).
- Far j−2 but not near: write (p,u,q,f,g)=(b_{j−2},a_{j−1},b_{j−1},a_j,b_j). Replace by (u,f,p,g,q).
- Far and near: same window replaced by (u,f,p,q,g).
These permutations preserve a_j before b_j, put exactly the designated earlier b_i between them, and keep every later woman after both. Any earlier a_i may be on either side, but cannot create a blocking pair as verified below.

### Women's lists
Call j special if it is the target of an edge i=j−2→j with i having no near successor. In this graph the special set is exactly {4,6,...,2m} (empty if m=1).
For a_j, normally swap own (A_j,B_j)→(B_j,A_j). If j is special, instead modify (B_{j−1},A_j,B_j)→(B_j,A_j,B_{j−1}).
For b_i:
- No successor: baseline.
- Only near i+1: (A_i,B_i,A_{i+1})→(A_i,A_{i+1},B_i).
- Far i+2 but not near: write (f,g,r,u,s)=(A_i,B_i,A_{i+1},B_{i+1},A_{i+2}); replace by (f,s,g,r,u).
- Far and near: same window replaced by (f,r,s,g,u).
This again preserves A_i before B_i. Precisely the designated later A_j lie between A_i and B_i, and all other later men lie after both. All later men in a_i's list likewise lie after both local partners.

### Four-range verification
Use displacement relative to baseline. A label a_j in men's lists has displacement in [−2,+1]: the own A_j far permutation moves a_j −2, own B_j swap +1; if a_j is an intermediate u in another far window, −1. No other movement. A label b_j has displacement in [−1,+2]: own B_j swap −1; own far-only row may move b_j −1; when b_j is p or q in another row, movement from 0 to +2. Thus spans at most 3 on male lists.
For female lists:
* Nonspecial A_j: displacement in [−1,+1], since own a_j swap +1 and b_i near/both windows shift r or s −1 at most; a far-only window shifts r +1 and s −3, but the latter target is special by definition. Own b_j keeps A_j fixed. A special preceding-block adjustment moves only B labels, aside from its own A unchanged.
* Special A_j: displacement in [−3,0]. Own a_j uses the adjusted permutation and leaves A_j fixed. Its index is even ≤2m; the only +1 movement from the r entry of a far-only window is at an odd index, so cannot occur. Near/both shifts are nonpositive, and far-only s moves −3.
* Nonspecial B_j: displacement in [−1,+2]. Own ordinary a_j swap −1. May be B_{i−1} in a special adjusted row, shift +2. Own b_j may move +1 or +2; intermediate u in far windows +1.
* Special B_j: displacement in [−2,+1]. Own special a_j row moves B_j −2. Cannot be predecessor B_{i−1} of special i (special indices even). Its own b_j row is far-only or near-only because pre spines e_l for l<m have only far successor, and e_m only near successor; hence shift +1. Intermediate u still only +1.
Every label lies within 4 consecutive ranks over all opposite lists. At boundaries all named entries exist precisely when the relevant edge exists. No appeal to a general bandwidth realization theorem is required.

### Exact stable matchings
If a matching is blockwise local, within each block either local state is internally stable by the alternating preferences. A man in earlier block i never wants a later woman j above either local partner. A woman in earlier block i likewise never prefers a later man j above her local partners except b_i and a designated man A_j. For each such designated edge, the man A_j ranks exactly b_i between a_j and b_j, hence wants her iff x_j=1, and b_i ranks him between her post- and pre-husbands A_i and B_i, hence wants him iff x_i=0. Thus blockwise matching is stable iff x_j≤x_i for every edge. In particular the all-zero and all-one matchings are stable.

We must also exclude cross-block stable matchings; do not assume a restricted incomplete list model. The male-optimal stable matching dominates the all-zero stable matching for every man. Since each man's local pre-partner is his top partner within his own block, and all later women are below it, any man changing to a strictly better partner must move to an earlier block. In any bijection the sum of indices of assigned women's blocks equals the fixed sum of men's block indices. Hence no such earlier move is possible without a later move; all-zero is male-optimal. Symmetrically all-one is female-optimal: every woman's local post-partner is her best in her block and every later man is below it (including the special adjusted a_j row). An improving matching could only shift women to earlier blocks, again impossible. In any stable matching every man is bounded between his partners in these two extremal stable matchings by the classical stable-matching lattice theorem (or the women-optimal matching being men-pessimal). Thus no man can be assigned a later woman than his own block, because all later women rank below both extremes. By the same sum-of-block-indices argument, no man can be assigned an earlier woman either. All stable matchings are therefore blockwise, and exactly the order ideals of the specified directed graph, with x=1 for included vertices.

Each bit flip reverses the relative welfare of the two sexes of the local block; the source stable-matching order corresponds to inclusion (possibly reversed depending orientation). The lattice covers are precisely adding/removing a single prerequisite-allowed block: any two comparable ideals differing by ≥2 elements have an intermediate ideal obtained by adding a minimal missing element. Consequently all edges of the original walk R change exactly one bit, and they are two-pair rotations. No alternate rotation can bypass the cut below.

### Conductance and counting
Let T be the set of ideals containing the first post-spine o_1. Before o_1 is included, the chosen pre-spine nodes are a prefix of length l∈{0,...,m}; exactly its first l pre-branches forced, remaining pre-branches free, all post nodes absent. Therefore |T^c|=sum_{l=0}^m 2^{m−l}=2^{m+1}−1. When o_1 is included all pre-spines and branches forced; post-spines form a prefix of length r∈{1,...,m}, and each of its r post-branches is free, while later branches absent. Hence |T|=sum_{r=1}^m 2^r=2^{m+1}−2, and |Ω|=2^{m+2}−3. T is the smaller side.

The unique edge between T and T^c flips o_1 with all pre nodes included and all other post nodes absent: prerequisites force all pre vertices for addition, and any extra post vertex would prevent deletion. Its transition weight is exactly 2/(3n), source rule. Thus Q(T,T^c)=2/(3n|Ω|) and Φ_T=2/[3n(2^{m+1}−2)]. Starting from π(·|T), the probability to leave T in the first h steps is at most hΦ_T, because each time's unconditional initial-stationary flow across the cut is Q and conditioning on X_0∈T multiplies by at most 1/π(T). Consequently TV from π at time h≥π(T^c)−hΦ_T≥1/2−hΦ_T. By convexity some deterministic start achieves at least this distance. Thus t_mix(1/4) is at least 1/(4Φ_T) up to integer rounding, namely Ω(n2^{n/8}). QED.

## Novelty and checks
Current MNS README cached blob b59cb0c063e9b5f58e0c9a926d516bc15078f6ce title/author/topic exact negative. Independent fresh complete official LTS 91,594 rows at 2026-12-26 11:19:48 UTC, exact author/name/title/spouse-swapping/3–4 range semantic zero; actual ProbXiv direct Bhatnagar, stable marriages, spouse-swapping zero; direct EulerSolve index title no result. Targeted external, aiXiv, Zenodo searches no matching direct later proof. Christine Cheng and Will Rosenbaum, *Stable Matchings with Restricted Preferences: Structure and Complexity*, arXiv:2008.08480, proves bounded pathwidth (as a function of k) and FPT exact uniform sampling for the k-range model; this does not assert mixing of the specific original lattice walk, nor the exact k=4 construction. Credit this prior later alternative sampling result, plus BGR's original exponential bottleneck and classical lattice theorem. No novelty claim for arbitrary bounded pathwidth realizations. No absolute literature-firstness assertion; aiXiv direct API unavailable. Bibliography should contain metadata only.

Diagnostic JS independently enumerates EVERY perfect matching for m=1 (n=8), and every blockwise matching for m≤4, verifying exactly 5,13,29,61 stable bit-configurations and rank range. This is diagnostic only; proof above handles all n. The initial proposed broad construction failed the automated female-side range check; the corrected special even-target adjustment and adjacent central link are essential. Do NOT state the unverified generic claim of arbitrary edge sets at distance ≤2.

Exact reproducible diagnostic:

```js
function instance(t,edges) {
 const n=2*t, base=Array.from({length:n},(_,i)=>i);
 const E=new Set(edges.map(([i,j])=>i+":"+j));
 const male=[],female=[];
 const change=(p,start,word)=>{p.splice(start,word.length,...word);return p};
 for(let j=0;j<t;j++){
  const a=2*j,b=a+1,near=E.has((j-1)+":"+j),far=E.has((j-2)+":"+j);
  let p=base.slice();
  if(far) {const x=a-3,u=a-2,y=a-1;
   change(p,x,near?[u,a,x,y,b]:[u,a,x,b,y]);
  }else if(near)change(p,a-1,[a,a-1,b]);
  male[a]=p;male[b]=change(base.slice(),a,[b,a]);
  const next=E.has(j+":"+(j+1)),skip=E.has(j+":"+(j+2));
  const special=E.has((j-2)+":"+j)&&!E.has((j-2)+":"+(j-1));
  female[a]=special?change(base.slice(),a-1,[b,a,a-1]):change(base.slice(),a,[b,a]);p=base.slice();
  if(skip){const r=b+1,u=b+2,s=b+3;
   change(p,a,next?[a,r,s,b,u]:[a,s,b,r,u]);
  }else if(next)change(p,a,[a,b+1,b]);
  female[b]=p;
 }
 return {male,female};
}
function ranks(P){return P.map(p=>{let r=[];p.forEach((v,i)=>r[v]=i);return r;})}
function checkRange(P){let R=ranks(P);return Math.max(...R[0].map((_,i)=>Math.max(...R.map(r=>r[i]))-Math.min(...R.map(r=>r[i]))+1));}
function stable(R,S,p){let q=[];p.forEach((w,m)=>q[w]=m);for(let m=0;m<p.length;m++)for(let w=0;w<p.length;w++)if(R[m][w]<R[m][p[m]]&&S[w][m]<S[w][q[w]])return false;return true;}
function *permutations(a,k=0){if(k===a.length){yield a.slice();return;}for(let i=k;i<a.length;i++){[a[k],a[i]]=[a[i],a[k]];yield*permutations(a,k+1);[a[k],a[i]]=[a[i],a[k]];}}
function check(t,edges,exhaustive){let {male,female}=instance(t,edges),n=2*t;
 if(checkRange(male)>4||checkRange(female)>4)throw Error("range");
 let R=ranks(male),S=ranks(female),expected=0;
 for(let b=0;b<2**t;b++){let p=Array.from({length:n},(_,i)=>i^(b>>(i>>1)&1));let ideal=edges.every(([i,j])=>!(b>>j&1)||(b>>i&1));if(ideal)expected++;if(stable(R,S,p)!==ideal)throw Error("ideal");}
 if(exhaustive){let count=0;for(let p of permutations(Array.from({length:n},(_,i)=>i)))if(stable(R,S,p))count++;if(count!==expected)throw Error("extra stable matchings");}
 return expected;
}

let counts=[];function comb(m){let t=4*m,E=[];for(let k=1;k<m;k++)E.push([2*k-1,2*k+1]);E.push([2*m-1,2*m]);for(let k=1;k<m;k++)E.push([2*m+2*k-2,2*m+2*k]);for(let k=1;k<=m;k++)E.push([2*k-2,2*k-1]);for(let k=1;k<=m;k++)E.push([2*m+2*k-2,2*m+2*k-1]);return [t,E];}
for(let m=1;m<=4;m++){let [t,E]=comb(m);counts.push(check(t,E,m===1));}
text({counts});
```

