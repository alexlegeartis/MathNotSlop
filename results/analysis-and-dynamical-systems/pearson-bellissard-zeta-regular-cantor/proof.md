# Zeta-Regular Cantor Sets with Zero Hausdorff Dimension and Prescribed Connes Measure (2008/2009)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 24 December 2026; revised 31 December 2026

## Abstract
We construct, for every $s>0$ and every Borel probability on binary Cantor space, a compatible ultrametric of Hausdorff dimension zero and upper box dimension $s$, with full spectral zeta function $2\zeta_{\mathrm R}(z/s)$ and exactly the prescribed Connes measure. This refutes the proposed dimension equality of Pearson and Bellissard (2008/2009). We also answer their measure question by giving an exact cylinder-density criterion using the classical density comparisons, with a domination bound in the bounded-branching case.

## The two questions
In Section 10 of their [February 2008 preprint](https://arxiv.org/pdf/0802.1336v1#page=29), reprised in the 2009 article ([Pearson–Bellissard (2009)](https://doi.org/10.4171/JNCG/43); p. 476), John Pearson and Jean Bellissard ask whether zeta-regularity ensures that the
> “Hausdorff dimension and upper box dimension coincide”
and seek conditions under which the natural measure $\mu$ of a zeta-regular Cantor set is Hausdorff measure. We interpret the latter as equality with normalized $s$-dimensional Hausdorff measure, at the positive abscissa $s$, when that measure has positive finite mass.

A regular ultrametric on a Cantor set $X$ is one inducing its compact, totally disconnected topology with no isolated points. The reduced rooted Michon tree has vertices $v$ indexing clopen cylinders $[v]$, with positive diameters $w_v=\operatorname{diam}[v]$ that strictly decrease down edges. Every vertex has at least two children. We use the source's tree correspondence ([Pearson–Bellissard (2009)](https://doi.org/10.4171/JNCG/43); Propositions 3 and 6). A diameter choice $\tau$ chooses two points $\tau_+(v),\tau_-(v)$ of each cylinder at distance $w_v$. For complex $f\in C(X)$ the trace is
$$
\begin{aligned}
 \zeta_X(z)&=2\sum_v w_v^z,\\
 T_\tau(f,z)&=\sum_v w_v^z\bigl(f(\tau_+(v))+f(\tau_-(v))\bigr).
\end{aligned}
$$
Here $w^z=\exp(z\log w)$ for $w>0$. We use the full trace $\zeta_X$ of ([Pearson–Bellissard (2009)](https://doi.org/10.4171/JNCG/43); p. 451); their §6.1 instead calls $\sum_v w_v^z$ the zeta function. We write $R$ for the half-trace residue. The source's introduction and Definition 11 require real right residues; our example has a positive finite zeta residue and the normalized trace representation for every choice and continuous complex function.

## Prescribing the measure while separating dimensions
**Theorem 1.** For every $s>0$ and Borel probability $\nu$ on $\{0,1\}^{\mathbb N}$ there is a compatible ultrametric with binary reduced Michon tree, Hausdorff dimension zero and upper box dimension $s$. In its half-plane of absolute convergence $\operatorname{Re}z>s$ it has
$$
 \zeta_X(z)=2\zeta_{\mathrm R}(z/s),
 \qquad \lim_{t\downarrow s}(t-s)\zeta_X(t)=2s,
$$
where $\zeta_{\mathrm R}$ is the Riemann zeta function. For every diameter choice $\tau$ and every continuous complex $f$,
$$
 \lim_{t\downarrow s}\frac{T_\tau(f,t)}{\zeta_X(t)}=\int_X f\,d\nu,
 \qquad
 \lim_{t\downarrow s}(t-s)T_\tau(f,t)=2s\int_X f\,d\nu.
$$
In particular the space is zeta-regular and its Connes measure is $\nu$.

*Proof.*
The tree shape will be the ordinary full binary tree. We order its vertices so that late vertices are usually near a specified sample point, but right children receive exceptionally large ranks. The first property determines the limiting trace; the second makes all positive-dimensional Hausdorff measures vanish.

Take a sequence $x_1,x_2,\ldots$ in the binary product space whose empirical measures converge weakly to $\nu$, by Varadarajan's empirical convergence theorem ([Varadarajan (1958)](https://www.jstor.org/stable/25048365)). Equivalently, independent samples satisfy the strong law simultaneously on the countably many cylinders, and finite linear combinations of cylinder indicators uniformly approximate continuous functions. A deterministic sample satisfying these conclusions gives the desired sequence. For the original yes/no dimension question alone, the constant sequence and its Dirac law suffice; there is no need to use the empirical convergence theorem in that case.

Number finite binary words by positive integer codes: the empty word has code $1$ and the children of code $v$ have codes $2v$ and $2v+1$. The rank $r(v)$ is the position of $v$ in a list constructed as follows. Start with the root. When the current list has length $k$, let $m$ be the least unused positive code. Its parent is in the list because the parent's code is smaller. Call $m$ eligible if it is even or if $k+1\ge2^{r(\operatorname{parent}(m))}$. If $k$ is a square and $m$ is eligible, append $m$. Otherwise, follow $x_k$ from the root as far as the vertices already present allow. From its last present prefix, follow zero children until the first absent vertex, and append that vertex. This second choice is even, has a parent already present, and is always possible since the list is finite. Thus every chosen vertex is new, its parent precedes it, and every right child satisfies
$$
 r(v1)\ge2^{r(v)}.
\tag{1}
$$

Every vertex appears, by induction on its code. Once every smaller vertex has appeared, the least missing code either is chosen by an ordinary step or remains the least missing. Its parent's rank is fixed, so eventually it is eligible at every later step. The next sufficiently late square forces its insertion. We obtain a bijective ordering of the vertices.

For each prefix length $\ell$, all words of length $\ell$ have appeared by some finite stage. At later nonsquare steps the last present prefix of $x_k$ has length at least $\ell$, and the subsequent zero continuation preserves that prefix. Thus the inserted vertex, $x_k$ and all rays in the new vertex cylinder have the same first $\ell$ bits. The exceptional steps among the first $n$ are bounded by a fixed finite number plus $\sqrt n+1$, so their relative frequency tends to zero. This also establishes the cylinder frequency of ranked vertices for any prescribed $\nu$, without requiring the samples to visit cylinders of zero measure.

Give every vertex $v$ the diameter weight
$$
 w_v=r(v)^{-1/s}.
$$
The weights are positive, strictly decrease on child edges, and tend to zero down every ray. Indeed only finitely many exceed any positive threshold. Define the distance of distinct rays to be the weight of their longest common prefix. This is an ultrametric because agreement of initial bits is transitive. Its cylinders are the corresponding closed balls and generate the product topology, so this is a regular compact Cantor metric. Each cylinder attains its diameter $w_v$ between two rays with opposite next bits. Thus the metric and endpoint choices agree with the source's definitions.

All weights are exactly one copy of $k^{-1/s}$ for $k\ge1$. The $p$-series test shows that the abscissa is $s$, and in the half-plane of convergence
$$
 \zeta_X(z)=2\sum_{k\ge1} k^{-z/s}=2\zeta_{\mathrm R}(z/s).
$$
For $q>1$, elementary integral comparison gives
$$
 1\le (q-1)\sum_{k\ge1}k^{-q}\le q.
$$
Putting $q=t/s$ proves the finite positive full-trace residue $2s$ at $s$ (the half-trace residue is $s$). The old upper box dimension theorem of Pearson and Bellissard ([Pearson–Bellissard (2009)](https://doi.org/10.4171/JNCG/43); Theorem 2, p. 451) applies because the genuine binary tree has two children at every vertex, its diameter weights strictly decrease to zero, and its abscissa is $s$. Hence the upper box dimension is $s$.

To compute the measure, fix a real continuous $f$ and any diameter choice. Let $a_k$ be the mean of $f$ at the two chosen endpoints of the vertex of rank $k$. Compactness gives boundedness and uniform continuity. For every $\epsilon>0$, sharing sufficiently many first bits makes the difference of $f$ at two rays less than $\epsilon$. Except for a finite set and the square steps, the two endpoints of the vertex inserted at step $k$ share precisely such an initial segment with $x_k$. The contribution of the exceptional bounded differences divided by the number of terms tends to zero, and the rest have magnitude at most $\epsilon$. This proves that the Cesàro mean of $a_k$ converges to $A=\int f\,d\nu$; shifting the sample index by one and the initial root term does not affect the limit.

To pass from the Cesàro mean to the normalized trace, fix $\epsilon>0$. The prefix sums of $a_k-A-\epsilon$ are bounded above by a finite $C$. Since $k^{-q}$ decreases, finite summation by parts gives an upper bound $C$ for the weighted sum of these differences, and the limit exists absolutely for each $q>1$. Applying the same argument to $-a_k$ gives the lower bound. After division by $\sum_{k\ge1}k^{-q}$ and taking $q\downarrow1$, this denominator diverges, so the upper and lower bounds tend to $A\pm\epsilon$. Since $\epsilon$ is arbitrary,
$$
 \lim_{q\downarrow1}\frac{\sum_{k\ge1}k^{-q}a_k}{\sum_{k\ge1}k^{-q}}=A.
$$
With $q=t/s$, this is exactly the trace ratio. Multiplying by the finite positive residue gives the unnormalized residue limit. Applying the same argument to the real and imaginary parts of $f$ yields the complex limits, and the trace series converge absolutely when $\operatorname{Re}z>s$. The conclusion holds for every choice $\tau$.

Finally fix $a>0$. Rays with infinitely many $1$'s lie in the limsup of the right-child cylinders $[v1]$. By (1), the sum of their $a$-diameter costs is bounded by
$$
 \sum_v (w_{v1})^a\le\sum_v2^{-ar(v)/s}<\infty.
$$
Removing any finite initial segment of the ranked parents still covers this limsup. The remaining diameters and the remaining total cost tend to zero. Every other ray is eventually all-zero, and the set of such rays is countable. Both sets therefore have zero $a$-dimensional Hausdorff measure. This holds for every $a>0$, proving that the Hausdorff dimension is zero.
□

## Exact cylinder-density criterion
Use the reduced Michon cylinder structure of ([Pearson–Bellissard (2009)](https://doi.org/10.4171/JNCG/43); Propositions 3 and 6, Appendix A.2). Cylinders are nested or disjoint, strict containment makes diameter strictly smaller, each has finitely many ancestors, and every subset with positive diameter lies in its least common-prefix cylinder with exactly the same diameter. The cylinders are countable, clopen and arbitrarily small through every point. Fix a positive real $s$ and an arbitrary Borel probability $\mu$, and write $\lambda=\mathcal H^s$ using the diameter normalization. Define
$$
 L(x)=\limsup_{\substack{x\in[v]\\w_v\to0}}\frac{\mu([v])}{w_v^s}.
$$
In terms of the cofinal cutoffs $1/(n+1)$, $L$ is an infimum of suprema over countably many measurable cylinder ratios, so it is measurable.

The local comparison method is classical. In fact Edgar's centered-density theorem ([Edgar (2007)](https://nyjm.albany.edu/j/2007/13-4p.pdf); Theorem 4.15) gives the same two inequalities on a metric space for the centered covering measure and the blanketed gauge $r^s$. In an ultrametric, a set of positive diameter is contained in a ball with that diameter, and arbitrary small radius enlargement gives centered open covers with arbitrarily close diameter costs. Conversely an open ball of radius $r$ has diameter at most $r$. Thus the centered measure with this gauge equals diameter Hausdorff measure here. Taking radii just larger than each attained cylinder diameter also shows that the upper centered density is exactly $L$. We give the direct cylinder argument so that all normalization, disjointification and zero-density cases are explicit.

**Theorem 2.** For the above probability and exponent, on $E=\{0<L<\infty\}$ one has the identity of measures
$$
 \lambda|_E=L^{-1}\mu|_E,\qquad \lambda(\{L=\infty\})=0.
\tag{2}
$$
In particular $0<\lambda(X)<\infty$ and $\mu=\lambda/\lambda(X)$ if and only if $L$ is a positive finite constant $\mu$-almost everywhere and $\lambda(\{L=0\})=0$.

*Proof.*
First, for every $q>0$ and Borel $A\subseteq\{L>q\}$, choose arbitrarily small cylinders containing each point of $A$ with ratio greater than $q$, inside any open $U\supseteq A$. Retain the inclusion-maximal selected cylinders. These exist by the finite ancestor property, are pairwise disjoint, and cover $A$. Their total diameter cost is at most $\mu(U)/q$. Sending the diameter cutoff to zero and using outer regularity of $\mu$ gives
$$
 q\lambda(A)\le\mu(A),\qquad A\subseteq\{L>q\}.
\tag{3}
$$

Similarly let $A\subseteq\{L<q\}$ be Borel. Define $A_n$ to be the subset of $A$ on which every cylinder through a point, of diameter at most $1/(n+1)$, has ratio at most $q$. These are increasing measurable subsets exhausting $A$. A positive-diameter set at that cutoff meeting $A_n$ is contained in a cylinder with no greater diameter. Its $\mu$-mass restricted to $A_n$ is therefore at most $q$ times its diameter to the power $s$. A singleton has zero restricted mass by arbitrarily small cylinders through its point and $s>0$. Summing over any sufficiently small cover proves that the restricted mass is at most $q\mathcal H^s$ on all sets. Let $n\to\infty$ to obtain
$$
 \mu(A)\le q\lambda(A),\qquad A\subseteq\{L<q\}.
\tag{4}
$$

For $r>1$ finite, cover $E$ by the countably many measurable bands $\ell<L<r\ell$ with rational $\ell>0$. If $S$ is a Borel subset of such a band, (3) and (4) give
$$
 \ell\lambda(S)\le\mu(S)\le r\ell\lambda(S).
$$
The same inequalities with $\lambda$ replaced by $\eta=L^{-1}\mu|_E$ follow by integrating the pointwise bounds on $\ell/L$ and $r\ell/L$. Cancelling $\ell$ yields $\lambda(S)\le r\eta(S)$ and $\eta(S)\le r\lambda(S)$. Disjointify the countable overlapping bands and sum these bounds on the pieces of any Borel $S\subseteq E$. Let $r\downarrow1$. This proves the first identity in (2), allowing infinite values on both sides. On $\{L=\infty\}$, (3) for arbitrarily large finite $q$ and finiteness of $\mu$ give $\lambda=0$.

If $\mu=c\lambda$ where $c=1/\lambda(X)$ is positive finite, apply (3) on $\{L>q\}$ for $q>c$, and (4) on $\{L<q\}$ for $0<q<c$. Both sets have zero $\lambda$ and $\mu$-mass. Hence $L=c$ almost surely, and $\lambda(\{L=0\})=0$.

Conversely suppose $L=c$ $\mu$-almost everywhere for a positive finite $c$ and $\lambda(\{L=0\})=0$. On $E$, (2) gives $\lambda|_E=c^{-1}\mu|_E$. The complementary infinite-density set has zero $\lambda$-mass, and the zero-density set is null by hypothesis. Thus $\lambda=c^{-1}\mu$ globally and $\lambda(X)=1/c$. This proves the criterion.
□

## Bounded branching and a residue bound
For zeta-regular spaces of bounded branching the additional zero-density condition is automatic. The proof combines the old tree cover count with the spectral residue.

**Theorem 3.** Suppose every vertex has at most $D$ children, $D\ge2$, and the positive finite half-trace residue is
$$
 R=\lim_{t\downarrow s}(t-s)\sum_v w_v^t\in(0,\infty).
$$
Assume the normalized trace is represented by the Connes probability $\mu$ at $s>0$. Then
$$
 \lambda\le\frac{(D-1)R}{s}\mu.
\tag{5}
$$
In particular $\lambda$ is finite and $\lambda(\{L=0\})=0$. The criterion in Theorem 2 reduces to $L$ being a positive finite constant $\mu$-almost everywhere.

*Proof.*
Fix a cylinder $[i]$, and give each vertex $j$ the weight $b_j=w_j$ if it descends from $i$ (including $i$ itself), and $b_j=0$ otherwise. The half-trace of the continuous indicator of $[i]$ equals $\sum_j b_j^t$ plus contributions from finitely many strict ancestors, since all other cylinders are disjoint. Multiplication by $t-s$ kills these finitely many terms. The trace ratio and half-residue thus give
$$
 \lim_{t\downarrow s}(t-s)\sum_j b_j^t=R\mu([i]).
$$
The tree cover count in Pearson and Bellissard ([Pearson–Bellissard (2009)](https://doi.org/10.4171/JNCG/43); §6.3, pp. 460–461), applied to this subtree, gives a finite diameter-$\rho$ cover by cylinders of cardinality at most $1+(D-1)N(\rho)$, where $N(\rho)=\#\{j:b_j>\rho\}$ is finite. In fact splitting a cylinder into its children increases the number by the number of children minus one. For every finite $0<a<\lambda([i])$ this implies, for all sufficiently small $\rho$,
$$
 a\le[1+(D-1)N(\rho)]\rho^s.
$$
Fix a positive cutoff $r$ below which this holds. Set $d=D-1$. For $t>s$ the layer-cake identity for counting measure is
$$
 \sum_j b_j^t=\int_0^\infty \#\{j:b_j^t>u\}\,du.
$$
On $0<u<r^t$, apply the cover inequality with $\rho=u^{1/t}$:
$$
 a u^{-s/t}\le1+d\#\{j:b_j^t>u\}.
$$
Its right side is integrable on this interval since the descendant series converges. Integration gives
$$
 \frac{a(r^t)^{1-s/t}}{1-s/t}\le r^t+d\sum_j b_j^t.
$$
Multiplying by $t-s$ and taking $t\downarrow s$ gives $as\le dR\mu([i])$. This holds for every finite $a<\lambda([i])$; in particular the mass cannot be infinite. The argument also covers the trivial zero-mass case. Thus
$$
 \lambda([i])\le\frac{(D-1)R}{s}\mu([i]).
$$
Every open set is a disjoint countable union of its inclusion-maximal cylinders, by the finite ancestor property and arbitrarily small cylinders. Summation gives the same bound on open sets. By outer regularity of $\mu$ it extends to all Borel sets, proving (5). In particular $\lambda$ is finite. Apply (4) to $A=\{L=0\}$ for every $q>0$ to obtain $\mu(A)\le q\lambda(A)$ and hence $\mu(A)=0$. Domination gives $\lambda(A)=0$. The stated simplified criterion now follows from Theorem 2.
□

## An example with equal dimensions but unequal measures
The separation of the two dimensions is not necessary for the failure of normalized measure equality. This illustration uses two self-similar binary trees, following the familiar class of self-similar examples in ([Pearson–Bellissard (2009)](https://doi.org/10.4171/JNCG/43); §10). We include the full mathematical argument, although only its scalar residue calculation is included in the formal verification below.

Fix $s>0$, a common weight $w>0$ for the roots of the two branches, and a strictly larger weight for the root joining them. In one branch take child contraction factors $p^{1/s},(1-p)^{1/s}$ and in the other $q^{1/s},(1-q)^{1/s}$, where $p,q\in(0,1)$, with unequal entropies
$$
 H(p)=-p\log p-(1-p)\log(1-p)>0,
$$
and analogously $H(q)$; for instance $p=1/2,q=1/4$. The weights define a compatible ultrametric by the longest common prefix exactly as before. In the first branch, the Bernoulli probability of each cylinder of weight $u$ is $(u/w)^s$, so the diameter-cost covering inequality gives Hausdorff mass at least $w^s$. The level-$n$ cylinder cover has total cost exactly $w^s$, with diameters tending uniformly to zero, giving equality. The same holds for the other branch. Since each has finite positive $s$-Hausdorff mass, the joined space has Hausdorff dimension $s$ and each branch has normalized Hausdorff mass $1/2$.

In the first branch the half-trace series for $t>s$ is
$$
 B_p(t)=\sum_{n\ge0}w^t\bigl(p^{t/s}+(1-p)^{t/s}\bigr)^n
 =\frac{w^t}{1-p^{t/s}-(1-p)^{t/s}}.
$$
Its abscissa is $s$, and differentiation of the denominator at $s$ gives $H(p)/s$. Hence its half-residue is $w^ss/H(p)$, and the analogous residue in the second branch is $w^ss/H(q)$. The old upper box dimension theorem applies to this bounded binary tree, giving upper box dimension $s$. For every cylinder contained in a branch the same geometric-series expression with that cylinder's weight replaces $B_p(t)$ or $B_q(t)$; the finitely many ancestor terms vanish in the residue. Thus the normalized trace limits exist on cylinders, are positive and consistent, and by uniform approximation extend to every continuous function independently of choice. The joined space is zeta-regular. Its first branch has Connes mass
$$
 \frac{1/H(p)}{1/H(p)+1/H(q)}\ne\frac12.
$$
Thus equal dimensions do not by themselves imply equality of normalized measures.

## Related Work
Pearson and Bellissard already prove both equalities for their self-similar examples. Theorem 1 uses their old box theorem, but allows arbitrary probabilities and zero Hausdorff dimension without self-similarity or full support. Theorem 2 explicitly applies Edgar's classical density comparisons to the Connes measure.

Farsi, Gillaspy, Julien, Kang and Packer ([Farsi et al. (2017)](https://arxiv.org/abs/1701.05321v1); Theorem 3.14) establish measure equality for specific stationary higher-rank graph Bratteli diagrams. Bradley ([Bradley (2025)](https://doi.org/10.1002/mana.70066); §3) instead constructs Vladimirov–Pearson operators under additional measure conditions.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/9601d420a9c1a5ca80e32af0c2cb9e9474a3273a/results/analysis-and-dynamical-systems/pearson-bellissard-zeta-regular-cantor/lean) verifies Theorems 1–3, including the actual metric, diameters, absolute complex abscissa and all-choice trace limits. The proof uses four established results: the bounded-binary upper box theorem ([Pearson–Bellissard (2009)](https://doi.org/10.4171/JNCG/43); Theorem 2), Varadarajan's empirical convergence theorem ([Varadarajan (1958)](https://www.jstor.org/stable/25048365)) (only for arbitrary measures), the Michon cylinder structure ([Pearson–Bellissard (2009)](https://doi.org/10.4171/JNCG/43); Propositions 3 and 6), and the subtree split-count bound ([Pearson–Bellissard (2009)](https://doi.org/10.4171/JNCG/43); §6.3). The real zeta residue is checked internally; analytic continuation beyond convergence is not checked. Section 5 has only scalar series, residue and unequal-ratio verification, not the actual glued metric, dimensions or measures.

Mathlib provides the [Hausdorff comparison lemmas](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Hausdorff.lean#L541-L563) used here and a [zeta residue theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LSeries/RiemannZeta.lean#L242-L251), here replaced by a direct real computation. The [Tau Ceti contributors' formalization](https://github.com/TauCetiProject/TauCeti/blob/20ae8a5501ee5723520886dcce0052971b6901a7/TauCeti/Probability/Exchangeability/ConditionallyIID/WeakConvergence.lean) of conditional iid empirical convergence includes the iid case of Varadarajan. We retain the explicit input rather than importing that result. These are formalizations of ingredients, not of the two questions as a whole.

## AI Usage
OpenAI Dot developed the rank construction, cylinder-density application and residue domination, and the revised proofs of these results.

## AI Reviewers
Separate AI reviewers checked the original mathematical argument and then the revised proof, including its scope and external inputs. The latter replayed all twenty-seven Lean modules. No human expert review is claimed.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/analysis-and-dynamical-systems/pearson-bellissard-zeta-regular-cantor/note.pdf) used depth-stage enumeration, cylinder trace approximation and a Mellin integral. Sparse square steps, empirical endpoint averages and layer cake replace those arguments. Conclusions are unchanged; trace conventions and the illustration's partial formal coverage are explicit.

## References

- Patrick Erik Bradley. *Vladimirov–Pearson Operators on $\zeta$-Regular Ultrametric Cantor Sets*. Mathematische Nachrichten, 298(12):3779–3790, 2025. [DOI](https://doi.org/10.1002/mana.70066)
- G. A. Edgar. *Centered Densities and Fractal Measures*. New York Journal of Mathematics, 13:33–87, 2007. [Article](https://nyjm.albany.edu/j/2007/13-4p.pdf)
- Carla Farsi, Elizabeth Gillaspy, Antoine Julien, Sooran Kang, and Judith Packer. *Wavelets and Spectral Triples for Higher-Rank Graphs*, 2017. [arXiv:1701.05321v1](https://arxiv.org/abs/1701.05321v1)
- John Pearson and Jean Bellissard. *Noncommutative Riemannian Geometry and Diffusion on Ultrametric Cantor Sets*. Journal of Noncommutative Geometry, 3(3):447–480, 2009. [DOI](https://doi.org/10.4171/JNCG/43) · [arXiv:0802.1336v2](https://arxiv.org/abs/0802.1336v2)
- V. S. Varadarajan. *On the Convergence of Sample Probability Distributions*. Sankhyā: The Indian Journal of Statistics, 19(1/2):23–26, 1958. [Article](https://www.jstor.org/stable/25048365)
