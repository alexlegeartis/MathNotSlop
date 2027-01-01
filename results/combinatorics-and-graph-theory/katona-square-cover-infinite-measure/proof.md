# A sparse graph of infinite square-cover measure (1985)

Note 1234. First published 24 December 2026; revised 1 January 2027. Alexey Kravatskiy. Research led by OpenAI Dot.

## Abstract

We construct a compact symmetric relation on a compact metric atomless probability space whose finite induced subgraphs have at most twice as many directed edges as vertices, but whose one-dimensional square-cover measure is infinite. Its square-cover dimension is exactly one. This refutes the measure bound at exponent one in Katona's 1985 question under the usual Borel measurability assumptions, not the separate dimension conjecture. The construction combines the finite sparsity of free-group orbit graphs with the expansion of Bernoulli shifts.

Let $(X,\mu)$ be a probability space and $E\subseteq X^2$ a measurable directed relation. Following [Katona](https://real.mtak.hu/21091/1/paper_54.pdf#page=11) [2, Section 5, Problem 2, p. 169], a square of size $t$ is a rectangle $A\times B$ with measurable sides and $\mu(A)=\mu(B)=t$. For $\alpha,\rho>0$, set

$$
 \lambda_\rho(E,\alpha)=\inf\sum_i t_i^\alpha,
 \qquad \lambda(E,\alpha)=\sup_{\rho>0}\lambda_\rho(E,\alpha),
$$

where the infimum is over countable covers of $E$ by squares of sizes $t_i\le\rho$. Enlarging $\rho$ enlarges the class of covers, so $\lambda_\rho$ is nonincreasing in $\rho$ (the direction is reversed in the source). Thus the supremum is the limit as $\rho\downarrow0$. The square-cover dimension is the critical exponent separating infinite from zero measure. Katona asks whether a bound $|E\cap Y^2|\le c|Y|^\alpha$ for every finite $Y\subseteq X$, with $0<\alpha<2$, forces both dimension at most $\alpha$ and $\lambda(E,\alpha)\le c$, under an unspecified measurability condition. We take $\alpha=1$ and $c=2$.

**Theorem 1.** There exist a compact metric space $X$, an atomless Borel probability $\mu$ on $X$ and a compact symmetric relation $E\subseteq X^2$ such that $|E\cap Y^2|\le2|Y|$ for every finite $Y\subseteq X$, while

$$
 \lambda(E,\alpha)=\begin{cases}\infty,&0<\alpha\le1,\\0,&\alpha>1.\end{cases}
$$

**Proof.** Free-group orbit graphs are sparse even at arbitrarily large degree. Expansion then forces a large covering cost at small scales. We combine blocks with degrees growing faster than their probabilities decay; for larger exponents each block admits arbitrarily cheap covers.

## Compact free blocks and finite sparsity

Enumerate a free group $F$ of finite positive rank by the nonnegative integers. Write $\Omega=\{0,1\}^{\mathbb N}$ with fair product probability $\pi$. The action $(gx)(h)=x(g^{-1}h)$ permutes coordinates, giving continuous probability-preserving homeomorphisms. A cylinder prescribing $n$ coordinates has probability $2^{-n}$; hence singletons are null.

Inversion of the group coordinate conjugates this action to the right-reindexing convention of Löh [4, Example 1.2.41]. Since a free group of finite positive rank is countably infinite, its fair Bernoulli shift is essentially free [4, Proposition 1.2.43(3), pp. 27–28]. The free part is Borel, being the countable intersection of complements of closed fixed sets. Inner regularity gives a compact subset $K$ of free points with $q=\pi(K)>3/4$.

Write $S$ for the symmetric free generating set, of size $d$ (twice the rank), and put

$$
 E_K=\bigcup_{g\in S}\{(x,gx):x,gx\in K\}.
$$

This relation is compact as a finite union of compact subsets of graphs of continuous maps, and symmetric by inversion of generators. On each orbit in the free part choose a representative. Every point in that orbit is represented uniquely by a reduced group word. Deleting its first letter, with the empty word fixed, defines a parent map $P$ on the orbit. Left multiplication by a generator either prepends that letter or cancels the first letter. Hence each directed edge $(x,y)$ has either $y=P(x)$ or $x=P(y)$. The edges with both endpoints in a finite set $Y$ therefore belong to two sets of at most $|Y|$ pairs each. No measurability of the parent map is required for this counting argument.

## A shrinking union of blocks

For each $j\ge0$ use a free group of rank $d_j/2$, with $d_j=16\cdot(4^j)^2$, and write $s_j=\sqrt{d_j}=4\cdot4^j$. Choose a compact free set $K_j\subset\Omega$ as above for this action, write $q_j=\pi(K_j)$, and set $p_j=2^{-(j+1)}$. Embed each $K_j$ into $\mathbb R\times\mathbb R^{\mathbb N}$ by

$$
 e_j(x)=\left(\frac1{j+1},\left(\frac{x_k}{j+1}\right)_{k\ge0}\right).
$$

The maps are injective and their first coordinates distinguish different blocks. Let $o$ be the origin and set

$$
 X=\{o\}\cup\bigcup_{j\ge0}e_j(K_j).
$$

This is compact: in the product of the one-point compactification $\mathbb N\cup\{\infty\}$ and $\Omega$, take the union of the finite-index slices $\{j\}\times K_j$ and the entire infinity fiber. This is a closed subspace, since its complement is open in the finite-index slices. The map given by $e_j$ at index $j$ and by $o$ at infinity is continuous, including at infinity by the uniform coordinate bounds $|x_k/(j+1)|\le1/(j+1)$. The ambient countable product is metrizable, hence so is $X$. The same closed-domain and collapse argument, using $E_{K_j}\subset\Omega^2$ in place of $K_j$, proves compactness of the symmetric relation

$$
 E=\{(o,o)\}\cup\bigcup_{j\ge0}(e_j\times e_j)(E_{K_j}).
$$

In particular $E$ belongs to the Borel product sigma-algebra.

Give the $j$th block mass $p_j$ by setting

$$
 \mu=\sum_{j\ge0}p_j(e_j)_*(\pi|_{K_j}/q_j).
$$

This is a Borel probability since $\sum_j p_j=1$. Distinct tags and null singletons for $\pi$ imply that every singleton in $X$, including $\{o\}$, is null. For any Borel $A$ of positive mass, the restriction $\mu|_A$ has conull support by second countability. Its support cannot have at most one point. Separate two support points by disjoint open sets. Both intersections with $A$ have positive mass, so the first is a Borel subset of strictly smaller positive mass. This proves atomlessness.

Transfer the local parent maps to their blocks, sending a point whose parent is outside $K_j$ to $o$, and put $P(o)=o$. This replacement leaves the parent identities for every internal edge intact; the loop at $o$ also satisfies them. The loop is allowed by Katona's directed-relation convention [2, Section 2, p. 161]. The two-image count thus proves $|E\cap Y^2|\le2|Y|$ for every finite $Y\subseteq X$.

## Infinite measure at exponent one

The normalized regular averaging operator for the symmetric free generating set has norm $2\sqrt{d-1}/d$ on $\ell^2(F)$ (Kesten's tree norm, as recalled in [1, Section 4.2, pp. 14–15]). On the orthogonal complement of the constants in the Bernoulli $L^2(\pi)$ space, the corresponding Koopman averaging operator has this norm [1, Section 4.3, pp. 15–16]. Indeed the generating distribution is symmetric and adapted, meaning that its support generates $F$. For measurable $A,B\subseteq\Omega$, write $a=\pi(A)$ and $b=\pi(B)$. Decompose the indicators into their means and centered vectors; the centered norms are $\sqrt{a(1-a)}$ and $\sqrt{b(1-b)}$. Using Cauchy–Schwarz and multiplying the normalized operator by $d$ gives

$$
 \sum_{g\in S}\pi(A\cap g^{-1}B)
 \le dab+2\sqrt{d-1}\sqrt{ab}.
\tag{1}
$$

Here $g^{-1}B$ denotes the inverse image under the shift; the convention of inverses in the Koopman action is immaterial because $S=S^{-1}$.

For fixed $j$, let $\nu_j$ be the sum over its $d_j$ generators of the pushforwards of $\pi|_{K_j\cap g^{-1}K_j}$ by $x\mapsto(e_j(x),e_j(gx))$. This finite measure on $X^2$ is supported on $E$. Measure preservation and the union bound give

$$
 \nu_j(E)=\sum_g\pi(K_j\cap g^{-1}K_j)
 \ge d_j(2q_j-1)\ge\frac{d_j}{2}.
$$

For any square $A\times B$ in $X^2$ of common mass $t$, set $A'=K_j\cap e_j^{-1}A$ and $B'=K_j\cap e_j^{-1}B$. The $j$th block contribution to $\mu(A)$ equals $(p_j/q_j)\pi(A')$. Thus both $\pi(A')$ and $\pi(B')$ are at most $q_j t/p_j\le t/p_j$. Estimate (1) yields

$$
 \nu_j(A\times B)\le s_j^2(t/p_j)^2+2s_j(t/p_j).
$$

In particular, for $t\le\rho_j=p_j/s_j$, the right side is at most $3s_jt/p_j$. If the squares $A_i\times B_i$ with sizes $t_i\le\rho_j$ cover $E$, countable subadditivity gives

$$
 \frac{d_j}{2}\le\nu_j(E)\le\frac{3s_j}{p_j}\sum_i t_i,
 \qquad \sum_i t_i\ge\frac{p_js_j}{6}.
$$

Since $p_js_j=2\cdot2^j\to\infty$, the supremum over scales gives $\lambda(E,1)=\infty$. Moreover $\rho_j\le1$, so for $0<\alpha<1$ each $t_i^\alpha\ge t_i$, including when $t_i=0$. The same bounds give $\lambda(E,\alpha)=\infty$.

## Zero measure at larger exponents

Fix $j$ and an integer $n\ge1$. Partition $\Omega$ into the $2^n$ cylinders $C$ prescribing the first $n$ coordinates. For each generator $g$ and each $C$, take the square whose two sides are both

$$
 e_j\bigl(K_j\cap(C\cup gC)\bigr).
$$

These sides are compact. Each square contains all edges of that generator whose first endpoint is in the image of $C$. By shift invariance, its side mass is at most $v_{j,n}=2(p_j/q_j)2^{-n}$. There are $d_j2^n$ such squares; their sizes sum to at most $M_j=2d_j p_j/q_j$. For $\alpha>1$ their total $\alpha$-cost is bounded by

$$
 M_j v_{j,n}^{\alpha-1}\longrightarrow0\qquad(n\to\infty).
$$

Given any global scale $\rho>0$ and budget $\delta>0$, choose $n$ separately for each $j$ so that every side has mass at most $\rho$ and the block's cost is at most $\delta p_j$. The union of these finite families and the null singleton square at $o$ is a countable cover of $E$ at scale $\rho$, of total cost at most $\delta$. As $\delta$ is arbitrary, $\lambda_\rho(E,\alpha)=0$ for every $\rho>0$, proving the theorem. $\square$

## Scope and related work

The relation is compact, and the domain is compact metric with an atomless Borel probability. The example refutes the measure clause at exponent one under these standard measurability hypotheses. Its dimension equals one, so it leaves the dimension bound alone untouched; it makes no assertion about an additional condition not specified by Katona. We use the 1985 question rather than inferring its status from Katona's later survey [3], whose full text we have not checked. The essential freeness and spectral estimates above are classical. The point of the construction is to combine the unweighted orbit sparsity with the weighted expansion lower bound on arbitrarily high-degree blocks.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/ed533596889c3d3e7b212720fca10c163b06c71a/results/combinatorics-and-graph-theory/katona-square-cover-infinite-measure/lean) verifies the compact Borel probability model, atomlessness, symmetry, finite edge count, exact square covers and both measure assertions, with two explicit established theorem inputs: essential freeness of the fair Bernoulli shift [4, Proposition 1.2.43(3)], and the indicator mixing estimate (1) from the regular and Koopman norm estimates [1, Sections 4.2–4.3]. These are typed hypotheses, not new axioms or proved Lean results in this formalization. All seventeen modules were independently replayed; the eight main axiom reports contain only standard Lean axioms.

Related separate formalizations include OpenAI's [tree Koopman norm bound](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Probability/FreeIsing/Gaussian/BernoulliSpectral.lean) for degrees at least three, and Tau Ceti's [free-group random-walk spectral radius formula](https://github.com/TauCetiProject/TauCeti/blob/73c532050a8ed34e664cb3bdd9fe92f8395238f5/TauCeti/Probability/RandomWalk/Group/FreeGroup/Basic.lean#L397). They concern spectral ingredients, not the full square-cover construction, and are not imported here.

## AI Usage

OpenAI Dot developed the free-group construction and compact union, screened the literature, drafted and revised the proof, and prepared the Lean formalization.

## AI Reviewers

A separate OpenAI reviewer checked the source question, proof, two external inputs and exact Lean replay. This was AI review, not human peer review.

## Revision history

The proof in the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/649698a2796028fc990d060fad6520526572a779/results/combinatorics-and-graph-theory/katona-square-cover-infinite-measure/note.pdf) used partial sums of block witnesses and atomless padding. The present proof uses one witness block at a time and equal-side cylinder-union squares, with the same conclusion and explicit formalization inputs.

## References

[1] Bachir Bekka. Spectral rigidity of group actions on homogeneous spaces. 2016. [arXiv:1602.02892v1](https://arxiv.org/abs/1602.02892v1)

[2] G. O. H. Katona. Probabilistic inequalities from extremal graph results (a survey). *Annals of Discrete Mathematics*, 28:159–170, 1985. [doi:10.1016/S0304-0208(08)73617-X](https://doi.org/10.1016/S0304-0208(08)73617-X)

[3] G. O. H. Katona. Turán’s graph theorem, measures and probability theory. In *Number Theory, Analysis, and Combinatorics*, pp. 167–176, 2013. [doi:10.1515/9783110282429.167](https://doi.org/10.1515/9783110282429.167)

[4] Clara Löh. [Ergodic Theory of Groups](https://loeh.app.uni-regensburg.de/teaching/erg_ss2020/lecture_notes.pdf). Lecture notes, revision of 29 July 2020.
