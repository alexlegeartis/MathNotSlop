# A comparison of approximation and Hilbert numbers (2015)

Note 486

Alexey Kravatskiy  
Research led by OpenAI Dot

First published 22 December 2026; revised 1 January 2027

## Abstract

The operator-ideal inclusion asked by Pietsch (2015) follows from a pointwise inequality established by Ullrich in August 2026. We record its telescoping product consequence and a direct summability argument giving the endpoint estimate with constant $e$. The power loss in the comparison is optimal, as witnessed by the inclusion $\ell^1\to\ell^\infty$. All these conclusions follow from earlier results; the original version's rank-one elimination argument was an alternative derivation.

For bounded linear maps $S:X\to Y$ between real or complex normed spaces, put

$$
a_j(S)=\inf_{\operatorname{rank}F<j}\|S-F\|,\qquad
h_j(S)=\sup_{\|A\|,\|B\|\le1} a_j(BSA),\quad j\ge1,
$$

where $A:\ell^2\to X$, $B:Y\to\ell^2$, and the approximants $F$ are bounded linear. Write $\mathcal L_p^{\rm app}$ and $\mathcal L_q^{\rm hilb}$ for the corresponding ideals defined by summability of the $p$-powers of $a_j$ and the $q$-powers of $h_j$. Pietsch [4, p. 375] asks:

> Does $\mathcal L_q^{\rm hilb}\subseteq\mathcal L_p^{\rm app}$ hold whenever $1/q\ge 1/p+1$, for $0<p,q<\infty$?
>
> [Pietsch, Question A, p. 375 (2015), paraphrased](https://publications.mfo.de/bitstream/handle/mfo/3454/OWR_2015_06.pdf?isAllowed=y&sequence=1#page=7)

Ullrich's August 2026 preprint [6, Theorem 1 and proof of Lemma 4] already implies the affirmative answer. Here we give the product and summability consequences explicitly. The first step also explains why no projection factor is needed.

## The pointwise input and the product estimate

Both sequences are nonnegative and nonincreasing by their definitions. The zero approximant gives $a_j(S)\le\|S\|$, and composition by contractions gives $h_j(S)\le\|S\|$. In what follows we use the precise earlier bound

$$
a_j(S)\le\frac{j^j}{(j-1)^{j-1}}\,h_j(S),\qquad j\ge1,
\tag{1}
$$

with $0^0=1$. To see the exact coefficient in Ullrich's proof [6, Lemmas 3–4, pp. 8–9], let $\Delta_n$ be the supremum of $|\det(BSA)|$ over contractions $A:\ell_2^n\to X$, $B:Y\to\ell_2^n$. For his zero-based index $n=j-1\ge1$, the maximizing choice $\lambda=1/(n+1)$ of the weight in Lemma 4 gives

$$
\Delta_{n+1}\ge\frac{n^n}{(n+1)^{n+1}}\,a_{n+1}(S)\Delta_n,
\qquad \Delta_{n+1}\le h_{n+1}(S)\Delta_n
$$

by Lemma 3 for the second inequality, where the numbers are now written in our one-based indexing. For complex scalars take determinant moduli and choose a phase for the norming functional. Divide when $\Delta_n>0$; otherwise the rank is below $n$ and $a_{n+1}=0$. At $j=1$ we have $a_1(S)=\|S\|=h_1(S)$. This proves (1) from the cited result; its weaker consequence $a_j(S)\le ejh_j(S)$ is Ullrich's Theorem 1.

**Theorem 1.** For every $n\ge1$,

$$
\prod_{j=1}^{n}a_j(S)\le n^n\prod_{j=1}^{n}h_j(S),\qquad
a_n(S)\le n\left(\prod_{j=1}^{n}h_j(S)\right)^{1/n}.
$$

*Proof.* Multiply (1) over $1\le j\le n$. The coefficients telescope, including the first coefficient $1$, to $n^n$. Each $a_j(S)$ for $j\le n$ is at least $a_n(S)$, so their product is at least $a_n(S)^n$. Taking the $n$-th root proves the second inequality, also when a factor vanishes. ◻

## The endpoint and smaller exponents

**Theorem 2.** Suppose $0<p,q<\infty$, $1/q\ge1+1/p$, and $(h_j(S))\in\ell_q$. Then $(a_j(S))\in\ell_p$. At the endpoint $q=p/(p+1)$,

$$
\|(a_j(S))\|_{\ell_p}\le e\|(h_j(S))\|_{\ell_q}.
$$

*Proof.* First take $q=p/(p+1)$ and write $D=\sum_{j\ge1}h_j(S)^q$. Monotonicity gives $jh_j(S)^q\le D$. From (1) and $(1+1/k)^k\le e$ for $k\ge1$, we have $a_j(S)\le ejh_j(S)$. Since $p=pq+q$,

$$
\begin{aligned}
a_j(S)^p&\le e^p j^p h_j(S)^p\\
&=e^p (j h_j(S)^q)^p h_j(S)^q\\
&\le e^p D^p h_j(S)^q.
\end{aligned}
$$

Summing gives $\sum_{j\ge1}a_j(S)^p\le e^p D^{p+1}$. Taking the $p$-th root and using $1/q=1+1/p$ proves the asserted (quasi-)norm estimate, including the zero sequence. It improves the constant $e^{1+1/p}$ obtained by Carleman's inequality in the original version.

For any smaller positive $q$, let $r=p/(p+1)$. The hypothesis gives $q\le r$ and

$$
h_j(S)^r=h_j(S)^q h_j(S)^{r-q}\le h_j(S)^q h_1(S)^{r-q}.
$$

This remains true for zeros, interpreting exponent zero conventionally. Summability for $q$ therefore implies summability for $r$; the endpoint proves the inclusion throughout the required range. ◻

## The optimal power loss

For $\alpha>0$, let $M_n(\alpha,S)=\max_{1\le k\le n} k^\alpha h_k(S)$.

**Theorem 3.** For every $\alpha>0$ and $n\ge1$,

$$
a_n(S)\le e^\alpha n^{1-\alpha}M_n(\alpha,S).
$$

For $0<\alpha<1$ the stronger bound is $a_n(S)\le M_n(\alpha,S)$. The smallest possible loss exponent in an estimate of the form $a_n(S)\le C n^{\beta-\alpha}M_n(\alpha,S)$, with $C$ finite and independent of $n$, is $\min(\alpha,1)$. This holds over both the real and complex scalar fields.

*Proof.* For $\alpha\ge1$, use the pointwise estimate $a_n(S)\le en h_n(S)$ and $e\le e^\alpha$. For $0<\alpha<1$, use $a_n(S)\le\|S\|=h_1(S)\le M_n(\alpha,S)$.

For optimality consider the natural bounded inclusion $J:\ell^1\to\ell^\infty$. Ullrich [6, §2, items (i)–(ii)] recalls the classical approximation-number value $1/2$ for $n\ge2$ (Pietsch [3, 11.11.10]) and Hilbert numbers of order $1/n$ (Heinrich and Linde [1]). We recall the elementary approximation obstruction. The norm of $J$ is one. For a finite-rank bounded map $F:\ell^1\to\ell^\infty$, the images $Fe_i$ of the standard coordinate vectors lie in a bounded subset of a finite-dimensional normed space, hence have a convergent subsequence. For distinct $i,j$, $\|Je_i-Je_j\|_\infty=1$, so

$$
1\le2\|J-F\|+\|Fe_i-Fe_j\|_\infty.
$$

Arbitrarily close pairs from the subsequence imply $\|J-F\|\ge1/2$. Taking the infimum over approximants gives $a_n(J)\ge1/2$ for every $n\ge1$.

The exact formula $h_n(J)=1/n$ is proved in Ullrich's earlier [Lean formalization of this inclusion](https://github.com/mario-ullrich/Lean-SNumbers/blob/085b29905f46bc4e61e19be642699153bdb99c2d/SNumbers/Examples/IdentityL1Linfty.lean#L677-L679) (September 2026 snapshot). The ratio normalization there agrees with our contraction formulation: for nonzero $A,B$, rescale to $A/\|A\|$, $B/\|B\|$ and use homogeneity of approximation numbers, obtained by scaling the approximants. Conversely, contractions yield ratios at least as large as their unnormalized compression values. Zero compressions contribute zero. Both suprema therefore agree.

Consequently $M_n(\alpha,J)\le n^{\max(0,\alpha-1)}$. If $\beta<\min(\alpha,1)$, the proposed estimate would give

$$
\frac12\le a_n(J)\le C n^{\beta-\min(\alpha,1)}\longrightarrow0,
$$

a contradiction even if $C$ depends on $J$ and $\alpha$. No optimal numerical constant is claimed. ◻

## Related work and priority

Ullrich [5, Theorem 3 and Corollary 4], streamlining earlier work of Pietsch [3, 11.12.3], bounds Gelfand and Kolmogorov numbers by a geometric mean of Hilbert numbers and obtains the approximation-number loss $3/2$ using a projection bound. Krieg and Ullrich [2, Theorem 9.14 and Corollary 9.15, p. 419] give the corresponding bounds. Ullrich's August 2026 theorem [6], however, already gives the stronger same-index comparison with loss one, and its optimizing factor implies the product estimate above. The original note, first recorded on 22 December 2026, omitted this decisive antecedent. Its greedy rank-one residual argument gives an alternative determinant proof of the product estimate: its pivots directly control norm approximation residuals, unlike the determinant maxima used by Ullrich. The earlier theorem also settles the separate scale-local bound with the same index. We claim no new historical resolution of these questions.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/0fe57628aa07d4d3e7e938b628228565c95b42cc/results/analysis-and-dynamical-systems/pietsch-hilbert-approximation-numbers/lean) verifies the product, endpoint and all power-loss assertions for bounded linear maps over the real or complex scalars, using cardinal rank and actual scalar $\ell^2$. The formal indices start at zero. There are two established theorem inputs: Ullrich's exact pointwise inequality (1), and the exact Hilbert-number formula for $J$. Both were previously proved in his Lean-SNumbers library ([pointwise comparison](https://github.com/mario-ullrich/Lean-SNumbers/blob/085b29905f46bc4e61e19be642699153bdb99c2d/SNumbers/MaxDifference.lean#L868-L897) and [inclusion formula](https://github.com/mario-ullrich/Lean-SNumbers/blob/085b29905f46bc4e61e19be642699153bdb99c2d/SNumbers/Examples/IdentityL1Linfty.lean#L677-L679), 7 September 2026 snapshot). They are explicit hypotheses of the present formalization, not imported proofs. The ratio/contraction equivalence, telescoping, all exponent ranges, endpoint constants, approximation-number obstruction and sharpness follow in the checked code. All nine modules were independently replayed and the seventeen reported conclusions use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the original rank-one residual argument, the revised summability proof and the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, established inputs, formal correspondence and prior results. This is not human peer review.

## Revision history

We correct the attribution to the earlier pointwise theorem and its formalization. The original valid determinant proof is replaced by a shorter derivation from that theorem, avoiding Carleman's inequality and retaining all original scope and a stronger endpoint constant. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/a9f632f8e6bd3186f8b973d9791af4bda70018b8/results/analysis-and-dynamical-systems/pietsch-hilbert-approximation-numbers/note.pdf).

## References

[1] S. Heinrich and R. Linde. On the asymptotic behaviour of Hilbert numbers. *Mathematische Nachrichten*, 119(1):117–120, 1984. [doi:10.1002/mana.19841190109](https://doi.org/10.1002/mana.19841190109)

[2] David Krieg and Mario Ullrich. Approximation of functions: Optimal sampling and complexity. *Acta Numerica*, 35:273–457, 2026. [doi:10.1017/S0962492925100287](https://doi.org/10.1017/S0962492925100287) · [arXiv:2602.02066v2](https://arxiv.org/abs/2602.02066v2)

[3] Albrecht Pietsch. *Operator Ideals*, volume 20 of *North-Holland Mathematical Library*. North-Holland, 1980.

[4] Albrecht Pietsch. Open problems concerning s-numbers and operator ideals. *Oberwolfach Reports*, 12(1):375, 2015. [doi:10.4171/OWR/2015/6](https://doi.org/10.4171/OWR/2015/6)

[5] Mario Ullrich. Inequalities between s-numbers. *Advances in Operator Theory*, 9(4):82, 2024. [doi:10.1007/s43036-024-00386-x](https://doi.org/10.1007/s43036-024-00386-x) · [arXiv:2405.05509v2](https://arxiv.org/abs/2405.05509v2)

[6] Mario Ullrich. On bounds between all s-numbers and widths of convex sets, 2026. [arXiv:2608.05024v1](https://arxiv.org/abs/2608.05024v1)
