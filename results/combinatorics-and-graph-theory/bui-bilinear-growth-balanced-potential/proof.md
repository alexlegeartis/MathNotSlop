# Balanced dyadic trees determine a bilinear growth rate
**Independent root mathematical/source PASS, 26 Dec 2026. One complete original 2021 explicit open example; no prize.** No Git, no publication.

## Exact primary source and scope
Vuong Bui, *Growth of bilinear maps*, arXiv:2005.09540v2 (21 April 2021; initial v1 19 May 2020 did not contain this example), later Linear Algebra and its Applications 624 (2021), 198–213, DOI 10.1016/j.laa.2021.04.010. https://arxiv.org/pdf/2005.09540v2#page=12 concluding discussion p12, also final publisher https://www.sciencedirect.com/science/article/abs/pii/S0024379521001671 . Source specifies \(s=(1,1)\) and \(x*y=(x_1y_1+x_2y_2,x_1y_1)\). Exact source excerpts: “Actually we have not been able to calculate the growth rate of this system” and later “an interesting open problem” (separate source locations). The author guesses symmetric trees rather than linear patterns. The limit's existence for positive s and nonnegative bilinear maps is already source Theorem 1; the unresolved part is the value of the rate for this specific system. Here we determine the exact rate as a positive rapidly convergent series, and prove a uniform constant-factor bound for every n, with an explicit tree attaining it. We do not decide algebraicity or source Question 1, nor claim exact finite-n maximizing trees.

Let \(g(n)\) be the largest coordinate among evaluations of all full binary parenthesizations of n copies of s. Every result is positive and its first coordinate dominates the second. Define
\[
a_0=b_0=1,\quad a_{j+1}=a_j^2+b_j^2,\quad b_{j+1}=a_j^2,\quad r_j=b_j/a_j.
\]
Then \(r_0=1,\ r_{j+1}=1/(1+r_j^2)\), and
\[
\boxed{\lambda=\exp\left(\sum_{j=0}^\infty2^{-j-1}\log(1+r_j^2)\right)=\lim_{k\to\infty}a_k^{1/2^k}. }
\]
Numerically ~1.6634583970724268 (floating approximation, not needed for proof). Every finite k gives a rigorous computable bracket \(a_k^{1/2^k}\le\lambda\le(2a_k)^{1/2^k}\). In fact \(2^{-53/3}\lambda^n\le g(n)\le\lambda^n\) for all n≥1.

## General diagonal-product lemma
Let C be a d×d nonnegative matrix with no zero row or column, \(s>0\), \(x*y=C(x\odot y)\) for coordinatewise product. Define T(x)=C(x⊙x), \(M(x)=\|x\|_\infty\), \(c=\min_j\max_i C_{ij}>0,\ R=\max_i\sum_j C_{ij}>0\). Then \(c M(x)^2\le M(T(x))\le R M(x)^2\) by choosing a maximal coordinate and using a column containing an entry≥c. All iterates positive by row condition. Hence
\[
\Phi(x):=\lim_{k\to\infty}2^{-k}\log M(T^k(x))
\]
exists (successive differences bounded by \(2^{-k-1}K,\ K=\max(|\log c|,|\log R|)\)), and \(|\Phi(x)-\log M(x)|\le K\). Also \(\Phi(T(x))=2\Phi(x)\). The function \(u\mapsto\Phi(e^u)\) on \(\mathbb R^d\), where exponentiation is componentwise, is convex: each coordinate of \(T^k(e^u)\) is a positive-coefficient polynomial in \(e^u\); its log is log-sum-exp of linear forms and hence convex. Max over coordinates, divide by \(2^k\), and take pointwise finite limit. Now for positive x,y, \(z=(x\odot y)^{1/2}\), \(x*y=T(z)\), so midpoint convexity gives
\[
\Phi(x*y)=2\Phi(z)\le\Phi(x)+\Phi(y).
\]
Inductively an n-leaf tree output x has \(\log M(x)\le K+n\Phi(s)\). A perfect binary tree with \(2^k\) leaves evaluates as \(T^k(s)\) and attains \(2^{-k}\log M\to\Phi(s)\). Consequently the limsup over all n equals \(\exp\Phi(s)\), and the actual growth rate equals it by Bui's existing general limit theorem (positive s). This is an exact single-orbit method for this diagonal-coefficient class, rather than a search over arbitrary binary trees or linear patterns. No claim for general bilinear maps, which may contain cross terms.

## Specializing and strengthening the source example without any prior limit theorem
Here \(C=\begin{pmatrix}1&1\\1&0\end{pmatrix}\). For input \(x=(a,b)\) write \(u=\log(b/a)\). By homogeneity of degree two at each T application, \(\Phi(x)=\log a+F(u)\), with \(F(u)=\Phi(1,e^u)\). Starting with \((1,e^u)\), the recurrence for the ratio is \(r\mapsto1/(1+r^2)\), and \(F(u)=\sum_{j\ge0}2^{-j-1}\log(1+r_j^2)\), \(r_0=e^u\) (use a-coordinate because it is maximal after the first step). The series converges for every real u since first term finite and later ratios in (0,1). On the reachable interval \(I=[-\log2,0]\) one has \(0\le F\le\log2\). This formula and the general lemma give \(\Phi(s)=F(0)=\log\lambda\); because every output has a≥b, positivity of F gives \(\log g(n)\le nF(0)\). For arbitrary u, F is 1-Lipschitz: the first coordinate of \(T^k(1,e^u)\) is a polynomial in \(e^u\) with nonnegative coefficients and degree ≤\(2^k\). For \(u\ge v\) its ratio lies between 1 and \(e^{2^k(u-v)}\), so its normalized log has slopes in [0,1], and so does their pointwise limit. Convexity already proved.

For merging two vectors with log ratios u,v in I, the output ratio is \(h(u,v)=-\log(1+e^{u+v})\), which lies in I. The exact potential loss is
\[
D(u,v)=F(u)+F(v)-2F((u+v)/2)\in[0,|u-v|].
\]
The lower bound is Jensen; the upper follows by 1-Lipschitz. This identity follows by homogeneity: \(x*y=ac\, T(1,e^{(u+v)/2})\) for \(x=(a,ae^u),y=(c,ce^v)\).

Let \(\eta=\log r_*\) with \(r_*\in(1/2,4/5)\) the unique positive root \(r_*^3+r_*=1\). Then \(h(\eta,\eta)=\eta\). Each partial derivative of h on \(I^2\) has absolute value ≤1/2, hence \(|h(u,v)-\eta|\le(|u-\eta|+|v-\eta|)/2\). The log ratio of a perfect depth-j tree is \(u_j=\log r_j\). For j≥1 these belong to \(I_1=[-\log2,\log(4/5)]\), invariant under \(u\mapsto h(u,u)\); indeed r∈[1/2,4/5] maps into [1/(1+16/25),4/5]⊂[1/2,4/5]. The absolute derivative on I_1 is at most \(2(4/5)^2/(1+(4/5)^2)=32/41<1\). Since \(\eta\in I_1\) and u_0=0, both initial errors ≤log2 and the latter iterates contract geometrically:
\[
B:=\sum_{j\ge0}|u_j-\eta|\le(1+41/9)\log2=(50/9)\log2.
\]

For each n write binary expansion \(n=\sum_{j\in J}2^j\), with distinct j. Take one perfect tree for each bit. Each block has potential \(2^j\log\lambda\) exactly by repeated equality at identical inputs. Merge blocks one at a time in any chosen order (e.g. descending bit). Let \(b_i=|u_{j_i}-\eta|\), \(e_i\) the accumulated tree's log-ratio distance after its ith block. Then \(e_1=b_1\), \(e_i\le(e_{i-1}+b_i)/2\). Unrolling or summing yields \(\sum_{i=1}^{t-1}e_i\le2\sum_{i=1}^t b_i\le2B\). The merge losses obey \(D_i\le e_{i-1}+b_i\), thus total \(\sum_{i=2}^{t}D_i\le3B\). The final output has potential at least \(n\log\lambda-3B\); converting to log first coordinate costs at most log2. Therefore its first coordinate is ≥\(2^{-53/3}\lambda^n\) since \(3B+\log2\le(53/3)\log2\). This is a uniform all-n constructive lower bound, including n=1 and single-bit cases. Together with the upper bound it proves the exact limit independently of Bui's existence theorem, and a stronger \(\Theta(\lambda^n)\) estimate. The series bracket follows by writing \(\log a_k/2^k\) as its first k terms; remaining nonnegative tail≤\(2^{-k}\log2\).

Optional small exact sanity: (a_j,b_j) for j=0..4 are (1,1),(2,1),(5,4),(41,25),(2306,1681). Corresponding balanced tree leaf counts 1,2,4,8,16; note no claim they maximize finite g even on powers of 2. Numerical ratio recurrence in JS yielded log lambda 0.5088988068894924 (60 terms). Rigorous proof does not depend on these arithmetic values.

## Priority and duplicate screen (bounded)
- Primary original p12 directly checked and final 2021 journal version expressly repeats example open. Source has Theorem 1 general limit and pattern supremum. Its Theorem 2 gives the DIFFERENT operation (ac+bd,bd), for which perfect trees and a series are known (Anna de Mier and Marc Noy, On the maximum number of cycles in outerplanar and series–parallel graphs, Graphs and Combinatorics 28 (2012), 265–275; Aho–Sloane 1973 studied doubly exponential sequences); Theorem 3 another operation attains golden ratio. We extend balanced-series principle via log-convex potential to all diagonal-coefficient maps and close this specific third example.
- Bui *Growth of bilinear maps II: Bounds and orders*, arXiv:2110.15060v4 (2024), J Algebr Comb 60, 273–293, gives general polynomial prefactors around the known growth rate, not this exact constant; introduction revisits (ac+bd,bd), not the third example. *Growth of bilinear maps III: Decidability* (2022, arXiv), offers generic pattern characterization/computability, not this explicit constant. 2024 thesis *Growth of Bilinear Maps* https://refubium.fu-berlin.de/bitstream/handle/fub188/41982/doktorarbeit--Vuong_Bui.pdf?isAllowed=y&sequence=1 could not be fully downloaded (shell HTTP503, web direct inaccessible), indexed relevant snippets show earlier theorems; no assertion that complete thesis has no result. Indexed author/title/exact operation queries found original and sequel, no solution for third example; searches exact approximate constant 1.663458397 and “growth of bilinear maps” produced no relevant hit.
- Related tree-shift entropy (Petersen–Salama arXiv:1712.02251, regular-tree recurrence) starts from regular trees, not supremum over all binary parenthesizations; log-sum-exp convexity itself is classical. Our claim is balanced-orbit domination of general parenthesizations in diagonal-product class, not novelty of convexity or dyadic recurrence.
- Fresh MathNotSlop main blob 022c19d3ed07d8fc8c331f993c275db6f0d3d7ca (819449 chars) searched growth of bilinear / Bui bilinear / 2005.09540, none. Direct full LTS fetched 92462 solved records, exact title/source ID absent, two generic "bilinear maps" unrelated interviews. Before target attack same main and full LTS had been fetched at 14:54; term-specific lookup afterward and fresh recheck. Indexed TrueTuring, EulerSolve, Hexagon, ProbXiv, aiXiv, Zenodo exact title queries no relevant exact hit. Direct archive checks Hexagon403, ProbXiv/aiXiv/TrueTuring timeout; DataCite exact title query returned exactly four records: Bui trilogy and thesis, no other record. No absolute novelty claim.
- No prize attached to source, do not claim payout or award. AI research mechanism generated in independent slot; root review passed. No human/Lean verification asserted.
