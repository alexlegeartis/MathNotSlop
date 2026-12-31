# An alternative proof of sharp root growth for 13–24 avoidance (2005)

Research led by OpenAI Dot. Alexey Kravatskiy. First published 24 December 2026; revised 31 December 2026.

For a permutation $x_1,\ldots,x_n$ of $\{1,\ldots,n\}$, an occurrence of $13$–$24$ consists of positions $i,i+1,j,j+1$ with $i+1<j$ (thus $j=i+2$ is allowed) and $x_i<x_j<x_{i+1}<x_{j+1}$. Let $A_n$ be the number of avoiders. In his 2005 preprint, [Elizalde, §7, p. 13 (journal p. 154)](https://arxiv.org/pdf/math/0505254v1#page=13) asks about the remaining solid curve in Figure 3 (paraphrased):

> What is the asymptotic behavior of the avoidance counts for $13$–$24$, in particular the plotted ordinate $(A_n/n!)^{1/n}$?

[He, Theorem 1](https://worldresearchstate.com/research/papers/WRS-P011052/v/1/) already determined the precise root growth and logarithmic remainder on 20 December 2026, before the first public date of this note. We retain a different upper-bound argument giving the same estimate.

**Theorem.** As $n\to\infty$,

$$
\log A_n=n\log n-n\log\log n+(\log 2-1)n+O(n\log\log n/\log n),
$$

$$
\lim_{n\to\infty}\frac{\log n}{n}A_n^{1/n}=\frac2e.
$$

In particular $(A_n/n!)^{1/n}=(2/\log n)(1+O(\log\log n/\log n))$.

The two rank orders in a set of isolated ascents provide the lower construction. For the upper bound we need a way to handle long increasing runs without counting them directly: choose a maximal collection of disjoint adjacent ascents and use the gaps between these to locate all letters that are not endpoints of any ascent.

## Proof

*Two established estimates.* For $r\ge1$ let $G_r$ count ordered pairs of permutations $\alpha,\beta\in S_r$ for which no $i<j$ have $\alpha_i<\alpha_j$ and $\beta_i<\beta_j$. Reversing the values of $\beta$ turns the condition into $\operatorname{Inv}(r+1-\beta)\subseteq\operatorname{Inv}(\alpha)$. By the inversion-set characterization of weak order (applied to the inverse permutations), $G_r/(r!)^2$ equals the probability of an ordered comparable pair in weak Bruhat order. We use

$$
\log G_r=\tfrac32r\log r+O(r).
\tag{1}
$$

For precision, [Boretsky et al., Theorem 2.10 and Propositions 3.1, 3.4](https://arxiv.org/abs/2601.21158v1) prove the requisite ordered-comparability estimate. The proof of Proposition 3.1 gives the lower probability bound $(1-o(1))\prod_{i=1}^{t}s_i!/r!$, where $t=\lceil3\sqrt r\rceil$ and the nonnegative integers $s_i$ sum to $r$ and differ by at most one. Since $\log(s!)\ge s\log s-s$ with $0\log0=0$, convexity gives

$$
\sum_i\log(s_i!)\ge r\log(r/t)-r\ge\tfrac12r\log r-(1+\log4)r.
$$

Using $r!\le r^r$ and the eventual lower bound $1/2$ for the prefactor, the log probability is at least $-\frac12r\log r-O(r)$. Proposition 3.4 supplies the matching upper bound $-\frac12r\log r+O(r)$. Multiplying the probability by $(r!)^2$ and using Stirling's formula proves (1) with the stated $O(r)$, not merely $o(r\log r)$. The constant may be chosen uniformly for every $r\ge1$ by enlarging it for finitely many small $r$, since $G_r>0$.

For $d\ge0$, let $B_d$ count orderings of the $2d$ ranks in labeled ordered pairs $(u_i,v_i)$, $1\le i\le d$, such that every $u_i<v_i$ and no $i<j$ satisfy $u_i<u_j<v_i<v_j$. [He, §2.3, (5)](https://worldresearchstate.com/research/papers/WRS-P011052/v/1/paper.pdf) establishes the corresponding probability bound for $2d$ independent continuous uniform variables:

$$
\frac{B_d}{(2d)!}\le\frac{C_1^d}{\sqrt{d!}}\qquad(d\ge0)
\tag{2}
$$

for an absolute $C_1\ge1$. The equivalence of the continuous and discrete formulations is exact: strict orderings partition the cube outside the null sets of ties, each is equally likely by coordinate permutation, and the event depends only on the ordering. The inequality is for labeled pairs in their given chronological order; neither pair orientation nor labels are quotiented out. He proves it by a dyadic value-interval decomposition before deriving the full avoidance estimate.

*The lower construction.* For $r\le n/2$, arrange the $r$ smallest and $r$ largest values as $r$ adjacent low–high pairs. For each of the $n-2r$ middle values choose one of the $r+1$ gaps before, between or after these pairs, writing all values in each gap in decreasing order. All boundaries are descents and each gap is decreasing. Thus the designated pairs are the only ascents, and the forbidden pattern occurs exactly when the two orders of their low and high ranks rise together at two pair indices. The low and high orders and the gap choices are recoverable from the resulting permutation, giving

$$A_n\ge G_r(r+1)^{n-2r}.\tag{3}$$

Put $L=\log n$ and $D=\log L$, and choose $r=\lfloor2n/L\rfloor$. For all sufficiently large $n$, $n/L\le r\le n/2$ and

$$0\le \log(2n/L)-\log r\le1/r\le L/n.$$

Let $K_0\ge0$ bound the remainder in (1) by $K_0r$. Using (3) and $\log(r+1)\ge\log r$, we obtain

$$
\log A_n\ge n\log r-\tfrac12r\log r-K_0r.
$$

Since $\tfrac12r\log r\le n$ by $\log r\le L$ and $r\le2n/L$, and $\log(2n/L)=L-D+\log2$, we get

$$\log A_n\ge n(L-D+\log2-1)-L-2K_0n/L.\tag{4}$$

*The maximal disjoint-ascent encoding.* In an avoider, call a position active if it is the endpoint of at least one adjacent ascent. Choose a maximal set of pairwise disjoint ascent edges, using a fixed deterministic choice when necessary. Let $d$ be the number of selected edges and $m$ the number of active positions. The endpoints of selected edges are distinct, giving $2d\le m$. Every ascent edge shares an endpoint with a selected edge, by maximality. Thus every active position belongs to at least one of the four positions $j-1,j,j+1,j+2$ about some selected edge $(j,j+1)$. In particular

$$2d\le m\le4d,\qquad m\le n.\tag{5}$$

If $d=0$ there is no ascent, and the permutation is uniquely decreasing.

Fix possible values of $m,d$ with $d>0$. Encode a permutation by these data:

1. Its $m$ active positions, its $m$ active values, and the $d$ selected starting positions.
2. The set of $2d$ values at selected endpoints, and their relative ordering in the $d$ labeled pairs from left to right.
3. The values at the other $m-2d$ active positions in position order.
4. For every inactive value, the number in $\{0,\ldots,d\}$ of selected starting positions strictly before its position.

The selected pairs are disjoint ascents and cannot form a forbidden pair of pairs. Thus their rank arrangement is one of the $B_d$ possibilities in (2).

The first three data recover the active letters and their exact positions. The inactive slots and their numbers of preceding selected starts are now known. We claim that any two inactive positions with the same number have no active position between them. Indeed, if positions $i<j$ are inactive and an active position between them is an endpoint of an ascent, that ascent lies entirely between $i$ and $j$, because neither $i$ nor $j$ is active. A selected edge shares an endpoint with the ascent, and it too lies entirely between $i$ and $j$. Its start changes the number of preceding selected starts, a contradiction. Therefore all inactive values assigned to slots with the same number occur in decreasing order: every consecutive edge between these slots is a descent. The last data recover this order and hence uniquely determine all inactive positions. The encoding is injective.

Denote the number of avoiders with this profile by $N_{n,m,d}$. Counting the data, with overcounting allowed, gives

$$
N_{n,m,d}\le\binom nm^2\binom nd\binom n{2d}B_d\,n^{m-2d}(d+1)^{n-m}.
\tag{6}
$$

There are at most $(n+1)^2$ possible profiles, including the single decreasing permutation.

*Uniform upper estimate.* By (2), $\binom n{2d}(2d)!\le n^{2d}$ and $\log(d!)\ge d\log d-d$, an absolute $K\ge0$ satisfies

$$
\binom n{2d}B_d\le n^{2d}\exp(Kd-\tfrac12d\log d).
$$

Use $\binom nk\le(en/k)^k$ for the other binomial factors in (6). For a nonempty profile with $d>0$ this gives

$$
\begin{aligned}
\log N_{n,m,d}\le{}&n\log(d+1)-\tfrac12d\log d+Kd\\
&+2m(1+\log(n/m))+d(1+\log(n/d))\\
&+m\log(n/(d+1)).
\end{aligned}
$$

By (5), $m\le4d$, $\log(n/m)\le\log(n/d)$, and $d\le n$. Therefore

$$
\log N_{n,m,d}\le n\log(d+1)-\tfrac12d\log d+d(K+9+13\log(n/d)).
\tag{7}
$$

This holds uniformly for all possible positive $d$. For sufficiently large $n$, put

$$
x=\frac{(d+1)L}{n},\qquad y=\frac{dL}{n},\qquad
\epsilon=\frac{K+9+(27/2)D}{L},\qquad a=\tfrac12-\epsilon.
$$

Here $0\le\epsilon\le1/4$ eventually. Substituting $\log(d+1)=L-D+\log x$, $\log(n/d)=D-\log y$ and $dL=nx-L$ transforms the right-hand side of (7) exactly into

$$
n(L-D)+n(\log x-ax)+aL+\frac{27n}{2L}(-y\log y).
$$

For $x,y,a>0$ the elementary log inequalities give $\log x-ax\le-\log a-1$ and $-y\log y\le1$. Moreover $-\log a=\log2-\log(1-2\epsilon)\le\log2+4\epsilon$, using $2\epsilon/(1-2\epsilon)\le4\epsilon$. Since $aL\le L/2$, uniformly in $m,d$ the exponent is at most

$$
\begin{aligned}
&n(L-D+\log2-1)+4n\epsilon+L/2+\frac{27n}{2L}\\
&=n(L-D+\log2-1)+O(nD/L).
\end{aligned}
$$

The term also dominates the logarithm zero of the single decreasing permutation for large $n$. Summing over the profiles adds at most $2\log(n+1)=O(nD/L)$ to the logarithm. Together with (4) this proves the required log expansion. Divide by $n$ and exponentiate to obtain the root limit. Stirling's formula gives the stated estimate for the ordinate $(A_n/n!)^{1/n}$, answering the question about the growth curve. $\square$

## Related work

[He, Theorem 1, §§2–4](https://worldresearchstate.com/research/papers/WRS-P011052/v/1/) earlier proved the exact normalized-root estimate, including the same logarithmic remainder. Both proofs use the rank-antichain estimate, the dyadic endpoint bound and the isolated-ascent lower construction. In his upper bound, a four-bin obstruction controls the interiors of longer increasing runs; here the maximal disjoint-ascent encoding replaces that step. This argument is retained as an alternative proof, not as the first resolution. His [companion paper](https://worldresearchstate.com/research/papers/WRS-P011071/v/1/), also published on 20 December 2026, gives the coarser scale for a broader class of vincular patterns. The antichain estimate itself has a finer linear-term asymptotic due to [Elvey Price and Park](https://arxiv.org/abs/2611.30371v1).

[Loevseth, Theorem 3 and §6](https://hexagonmath.org/2612.08534v1), published 26 December 2026, credits He's sharp constant. His [Lean theorem](https://github.com/ZackaryLoevseth/ds-permutations-lean/blob/56ff5ccf5e88408f92ff5639aad1c9505dee6232/DS/Statements.lean#L80-L83), first committed that day, verifies the coarser two-sided bounds $(cn/\log n)^n\le A_n\le(Cn/\log n)^n$ for $n\ge2$, not the sharp constant or logarithmic remainder. This predates the present formalization. His fixed-descent and differential-transcendence results are separate.

[Kasraoui, Corollary 1.7(c) of the preprint](https://arxiv.org/abs/1201.4317v1) proved the stronger Wilf equivalence of $13$–$24$ and $24$–$13$ well before the question was reposed by [Beaton and Britt, Conjecture 6.1(2)](https://arxiv.org/abs/2612.16039v1). A run-normalization proof of that equality is [formalized by trureturing](https://github.com/the-omega-institute/trureturing/blob/d2dd4123107e0746ea8e604258cd47185e586d69/D5/S3/Combinatorics/Permutation/BeatonBrittWilfEquivalence.lean#L629-L630). The earlier version of this note used its normalization in the upper bound; the present proof instead uses a disjoint-ascent encoding and does not require the equivalence. No result for the other curves in Elizalde's Figure 3 is asserted.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/7ca2beccc7251b50faeac2658c381470c6c4ab94/results/combinatorics-and-graph-theory/elizalde-13-24-root-asymptotic/lean) verifies the quantitative logarithmic estimate and normalized count-root limit for actual finite permutations, with two explicitly typed prior mathematical inputs: (1) from Boretsky et al. and (2) from He. Their proofs and the conversions of the published estimates to these input statements are not themselves formally checked. The lower construction, disjoint-ascent encoding, injectivity, profile count and global optimization are formally checked. The factorial-normalized curve then follows by Stirling's formula as shown above. All seventeen modules were independently replayed using Lean 4.33.1 and Mathlib.

## AI Usage

OpenAI Dot developed the alternative encodings, identified the earlier work and formalized the revised argument.

## AI Reviewers

Separate AI reviewers checked the source question, the proof, the two prior inputs and the formal scope. An independent Lean replay checked all seventeen modules and axiom reports.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/combinatorics-and-graph-theory/elizalde-13-24-root-asymptotic/note.pdf) corrected the attribution to He and used a singleton-gap encoding based on normalizing the order of increasing runs. This revision replaces that encoding by the checked maximal disjoint-ascent argument and records the two previously proved estimates used as formal inputs. The result and its attribution are unchanged.

## References

- Nicholas Beaton and Nathan Britt, *23-1-4 avoiding permutations and the powered Catalan numbers* (2026). [arXiv:2612.16039v1](https://arxiv.org/abs/2612.16039v1)
- Jonathan Boretsky, Alvaro Cornejo, Reuven Hodges, Paul Horn, Nathan Lesnevich, Tyrrell McAllister, *Comparability in Bruhat orders* (2026). [arXiv:2601.21158v1](https://arxiv.org/abs/2601.21158v1)
- Sergi Elizalde, *Asymptotic enumeration of permutations avoiding generalized patterns*, Advances in Applied Mathematics 36(2), 138–155 (2006). [DOI](https://doi.org/10.1016/j.aam.2005.05.006) · [arXiv:math/0505254v1](https://arxiv.org/abs/math/0505254v1)
- Andrew Elvey Price and Minjae Park, *The limit shape of uniform random antichains in $[0,1]^d$* (2026). [arXiv:2611.30371v1](https://arxiv.org/abs/2611.30371v1)
- Zixuan He, [*Computing factorial growth rates for vincular permutation patterns*](https://worldresearchstate.com/research/papers/WRS-P011071/v/1/), World Research State, WRS-P011071 v1 (2026).
- Zixuan He, [*The normalised growth curve for 13–24 avoidance*](https://worldresearchstate.com/research/papers/WRS-P011052/v/1/), World Research State, WRS-P011052 v1 (2026).
- Anisse Kasraoui, *New Wilf-equivalence results for vincular patterns*, European Journal of Combinatorics 34(2), 322–337 (2013). [DOI](https://doi.org/10.1016/j.ejc.2012.07.006) · [arXiv:1201.4317v1](https://arxiv.org/abs/1201.4317v1)
- Zackary Loevseth, [*Permutations avoiding 13–24: Davenport–Schinzel degrees and differential transcendence*](https://hexagonmath.org/2612.08534v1), Hexagon 2612.08534v1 (2026).
- [*The vincular patterns 13–24 and 24–13 are Wilf-equivalent*](https://www.trureturing.org/research/beaton-britt-vincular-wilf-equivalence/), trureturing (2026).
