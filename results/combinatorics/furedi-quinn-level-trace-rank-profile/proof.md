# The rank profile of level-trace extremal families (1984)

Note 2048. First published 27 December 2026; revised 1 January 2027. Alexey Kravatskiy. Research led by OpenAI Dot.

## Abstract

We prove Zoltán Füredi and F. Quinn's conjecture (1984) that all maximum finite set families avoiding a complete level as a trace have the same number of sets in each rank. In the complementary family, every coordinate cube of largest dimension has its bottom corner in one fixed rank. Euler characteristics of coordinate-face restrictions and finite Boolean-lattice inversion determine the rank polynomial explicitly. The known rank numbers of the original ordered model therefore hold for every maximum family.

Let $X=[n]$, let $0\le \ell\le t\le n$, and write $\mathcal F|_S=\{F\cap S:F\in\mathcal F\}$ for the trace of a family $\mathcal F\subseteq 2^X$ on $S$. We say that $\mathcal F$ avoids $K_\ell^t$ if every $t$-set $S$ has at least one $\ell$-subset missing from $\mathcal F|_S$. Füredi and Quinn constructed families of maximum possible cardinality $\sum_{i<t}\binom ni$ and asked whether every maximum family has exactly the same number of sets of each cardinality as their ordered construction $\mathcal F(n,t,\ell)$ [6, Conjecture 1, p. 196]. They proved the cases $\ell=1,t-1$ (for $t=3,\ell=2$ crediting Anstee on p. 197), besides the trivial endpoints. The question was repeated by Füredi and Pach [5, Conjecture 5.2] and discussed by Bousquet [3, p. 74]. We determine the rank polynomial of every maximum family, not a classification of extremizers.

**Theorem 1.** Suppose $\mathcal F$ is maximum among families avoiding $K_\ell^t$, put $r=n-t$, and let $U=2^X\setminus\mathcal F$. Then

$$
 P_{n,r,\ell}(z):=\sum_{a\in U}z^{|a|}
 = z^\ell\sum_{k=0}^r(z-1)^k\sum_{j=0}^{r-k}\binom nj\binom{n-j-\ell}{k}.
$$

In particular $\sum_{a\in\mathcal F}z^{|a|}=(1+z)^n-P_{n,r,\ell}(z)$ is independent of the maximum family, and agrees coefficient by coefficient with the original Füredi–Quinn construction.

**Proof.** *Coordinate cubes and extremality.*

For $U\subseteq 2^X$, say that $D$ is *shattered* if every subset of $D$ occurs as a trace, and that it is *strongly shattered* if a coordinate cube $a+2^D$ is contained in $U$, for some $a\subseteq X\setminus D$. Here $+$ denotes disjoint union. Write $\operatorname{sh}(U)$ and $\operatorname{st}(U)$ for these two collections. The sandwich inequalities are

$$
 |\operatorname{st}(U)|\le |U|\le |\operatorname{sh}(U)|.
$$

We call $U$ lower-extremal if equality holds on the left. The following inductive argument recalls the standard consequences needed for the Euler count.

Choose a coordinate $x$ and let $A,B$ be the slices with $x$ absent or present, deleting $x$ from the latter. Put $I=A\cap B$ and $W=A\cup B$. Separating directions according to whether $x$ is free gives

$$
\begin{aligned}
 |\operatorname{st}(U)|&=|\operatorname{st}(A)\cup\operatorname{st}(B)|+|\operatorname{st}(I)|,\\
 |\operatorname{sh}(U)|&=|\operatorname{sh}(W)|+|\operatorname{sh}(A)\cap\operatorname{sh}(B)|.
\end{aligned}
$$

Indeed, a cube whose support contains $x$ projects to a cube in both slices, and a cube whose support omits $x$ lies in one slice. For ordinary shattering the quantifiers give shattering of the union of the slices for a support omitting $x$, and the intersection of the shattering collections when $x$ is included. The containments $\operatorname{st}(I)\subseteq\operatorname{st}(A)\cap\operatorname{st}(B)$ and $\operatorname{sh}(W)\supseteq\operatorname{sh}(A)\cup\operatorname{sh}(B)$, together with the two identities, give the sandwich inequalities by induction.

If $U$ is lower-extremal, the first identity forces the slices to be lower-extremal and

$$
 \operatorname{st}(I)=\operatorname{st}(A)\cap\operatorname{st}(B).
$$

By induction the strongly and ordinarily shattered collections coincide on $A,B$. Hence $\operatorname{sh}(I)\subseteq\operatorname{st}(I)$, which forces lower-extremality of $I$ by the sandwich inequalities. Also $|\operatorname{st}(W)|\ge|\operatorname{st}(A)\cup\operatorname{st}(B)|=|A|+|B|-|I|=|W|$, so $W$ is lower-extremal. The second identity then gives $|\operatorname{sh}(U)|=|W|+|I|=|U|$, proving $\operatorname{sh}(U)=\operatorname{st}(U)$. Empty families and the single vertex on the empty ground set give the base cases.

For a missing trace on $X\setminus D$ of cardinality $\ell$, where $|D|=r$, its bottom $a$ satisfies $a+2^D\subseteq U$. Conversely, such a cube with $|a|=\ell$ gives a missing trace, since any $F$ with trace $a$ on $X\setminus D$ would be a member of that cube. Thus $U$ has one such cube for every $r$-element free set, and by restricting cubes it strongly shatters all sets of size at most $r$. The lower sandwich inequality yields

$$
 |U|\ge \sum_{i=0}^r\binom ni,
 \qquad |\mathcal F|\le \sum_{i<t}\binom ni.
$$

The original ordered-pattern model attains the bound. Interpret subsets as binary words; let $U_*$ consist of words containing the subsequence of $\ell$ ones followed by $t-\ell$ zeros. Fixing this pattern on any $t$-set in the ground order gives the required cube. The number of words containing $p$ ones followed by $q$ zeros equals the number of words with at least $p+q$ ones. For $p=0$ use bit complementation; for $p>0$ split by the first bit. A first zero cannot participate, whereas a first one may serve as the first selected one, leaving $p-1$ ones followed by $q$ zeros. Both counts satisfy the same recursions on length and empty-word cases. Thus $|U_*|=\sum_{i=t}^n\binom ni=\sum_{i=0}^r\binom ni$.

Its complement is the Füredi–Quinn model: for $\ell>0$ and rank at least $\ell$, the prohibited subsequence exists exactly when at least $t-\ell$ zeros follow the $\ell$-th one. Its absence is the original cut condition [6, p. 196], also written in [8, p. 15]; all words of rank less than $\ell$ are included. The shorthand cut condition in [5, Example 5.1] uses the selected $\ell$-th one, not a later unselected cut. Indeed, $n=4,t=3,\ell=1,E=\{1\}$ would incorrectly pass the cut at 4 despite the forbidden trace $100$ on $\{1,2,3\}$. When $\ell=0$ the pattern is $t$ zeros; when $\ell=t$ it is $t$ ones. For $t=0$ the only avoiding family is empty.

Consequently any complement $U$ of a maximum family has

$$
 \operatorname{st}(U)=\operatorname{sh}(U)=\{D\subseteq X:|D|\le r\},
 \qquad |U|=\sum_{i=0}^r\binom ni. \tag{1}
$$

Every chosen top cube has ranks between $\ell$ and $\ell+r$; restricting $U$ to these ranks therefore still strongly shatters all sets of size at most $r$, and the lower sandwich inequality forces this restriction to be all of $U$. Thus every vertex of $U$ has rank in that interval. There is exactly one cube with each $r$-element free set: if two different fixed patterns on its complement occurred, a coordinate where their bottom corners differ would be shattered together with the whole free set, contradicting (1).

For any $D\subseteq X$, set $U_D=\{a\subseteq X\setminus D:a+2^D\subseteq U\}$, so $U_\varnothing=U$. Two disjoint free sets compose: $(U_D)_S=U_{D\cup S}$. Indeed, putting every subset of $D$ on top of every subset of $S$ gives exactly all subsets of $D\cup S$; the bottom corner is disjoint from both. For $D=\{x\}$, the origin family is precisely the intersection of the two slices. Hence arbitrary origin families are lower-extremal by the slice-intersection property. For $|D|\le r$, a free set $S\subseteq X\setminus D$ is strongly shattered by $U_D$ exactly when $D\cup S$ is strongly shattered by $U$, by the composition identity. By (1),

$$
 \operatorname{st}(U_D)=\{S\subseteq X\setminus D:|S|\le r-|D|\},\qquad
 |U_D|=\sum_{i=0}^{r-|D|}\binom{n-|D|}{i}.
$$

For every free set of size $r-|D|$, the top cube on $D\cup S$ supplies in $U_D$ a cube with free set $S$ and bottom rank $\ell$. Thus $U_D$ inherits all the hypotheses in (1), with $n,r$ decreased by $|D|$ and $\ell$ unchanged. In particular its vertex ranks lie in $[\ell,\ell+r-|D|]$. For $|D|>r$ there is no such cube at all, so $U_D=\varnothing$.

*Euler moments and finite inversion.*

For a family of vertices $V\subseteq2^X$, count all its coordinate cubes with alternating signs:

$$
 \chi(V)=\sum_{D\subseteq X}(-1)^{|D|}|V_D|.
$$

It is the Euler characteristic of its finite cubical complex, including the vertices. If $V$ is lower-extremal and nonempty then $\chi(V)=1$. To see this, the same coordinate slices give $\chi(V)=\chi(A)+\chi(B)-\chi(I)$. Cubes not involving the coordinate are counted in their slice, and a free-coordinate cube corresponds to a cube in $I$ of one dimension less. All three of the slice families are lower-extremal. If both slices are nonempty, their strongly shattered sets contain the empty set, whence $\operatorname{st}(I)$ contains the empty set by the equality above. Thus $I\ne\varnothing$. Induction gives $1+1-1=1$; if just one slice is nonempty the count is also 1, and $\chi(\varnothing)=0$.

Fixing any number of coordinates to one preserves lower-extremality. Indeed, deleting a fixed coordinate gives the slice with that coordinate present, which is lower-extremal, and inserting a coordinate present in every vertex does not affect the strongly shattered collection or the number of vertices. Apply this one coordinate at a time.

For $0\le k\le r$, restrict $U$ to each face with a $k$-set $S$ of coordinates fixed to one. The restriction is nonempty because $S$ is shattered, and its Euler characteristic is one. When we sum their $\binom nk$ Euler characteristics, a cube on free set $D$ with bottom $a\in U_D$ contributes in precisely the $\binom{|a|}{k}$ faces with $S\subseteq a$. Therefore

$$
 \sum_{D\subseteq X}(-1)^{|D|}\sum_{a\in U_D}\binom{|a|}{k}=\binom nk.
 \tag{2}
$$

All bottom ranks are at least $\ell$, so use their shifted moments

$$
 M_k(D)=\sum_{a\in U_D}\binom{|a|-\ell}{k}.
$$

By Vandermonde's identity, $\binom{|a|}{k}=\sum_{i=0}^k\binom\ell{k-i}\binom{|a|-\ell}{i}$. Substitute this in (2). The same expansion of $\binom nk$ uses $\binom{n-\ell}i$ on the right. Induction on $k$ cancels the terms with $i<k$; the coefficient at $i=k$ is one. We obtain

$$
 \sum_{D\subseteq X}(-1)^{|D|}M_k(D)=\binom{n-\ell}{k}\quad(0\le k\le r).
 \tag{3}
$$

Apply (3) to every origin family $U_T$, using its inherited parameters and the composition law. For $|T|\le r-k$ this gives

$$
 \sum_{S\subseteq X\setminus T}(-1)^{|S|}M_k(T\cup S)=\binom{n-|T|-\ell}{k}.
 \tag{4}
$$

For $|T|>r-k$ the left side is zero since every such origin family is empty or has shifted rank strictly less than $k$. Sum (4), with zero in the other cases, over all $T\subseteq X$. The total coefficient of $M_k(D)$ on the left is $\sum_{T\subseteq D}(-1)^{|D\setminus T|}$, equal to one for $D=\varnothing$ and zero otherwise. This finite Boolean-lattice inversion gives the explicit shifted moments:

$$
 M_k(\varnothing)=\sum_{j=0}^{r-k}\binom nj\binom{n-j-\ell}{k}.
 \tag{5}
$$

Equivalently, the cancellation in the inversion can be proved by splitting both subset sums according to whether they contain the first coordinate; the extra terms cancel in pairs.

Finally $z^{|a|}=z^\ell\sum_{k=0}^r\binom{|a|-\ell}{k}(z-1)^k$, by the rank bound and the binomial theorem. Sum over $a\in U$ and insert (5). This is the formula of the theorem, as a polynomial identity (indeed valid in any commutative ring). Every rank of $U$ is its coefficient at the corresponding power of $z$; subtracting these coefficients from the Boolean lattice counts gives the ranks of $\mathcal F$. Since the expression is independent of the choice of maximum family, they agree with the Füredi–Quinn model. This proves their full conjecture, including the endpoint cases.

$\square$

## Related work and scope

Füredi and Quinn proved the sharp cardinality bound and gave the ordered model and its rank numbers; the conjecture concerns independence from the choice of maximum family. The [official issue catalogue](https://combinatorialpress.com/ars/vol18/) dates their article 1984, though the scan footer says 1983.

Bollobás and Radcliffe [2, §1, Theorem 2] establish the sandwich equality characterization and attribute the reverse Sauer inequality to Bollobás, Leader and Radcliffe [1]. Kusch and Mészáros [7, Lemma 1.8] characterize unique minimal missing trace patterns of shattering-extremal families (hence top-cube bottom uniqueness in the maximum case). Mészáros and Rónyai [8, p. 15] discuss elimination orders in the ordered model; Moran [9, Theorems 3.10, 3.14] gives shattering-equivalence and restriction theory.

Chalopin et al. [4, Theorems 3.1, 3.2, 3.5 and Corollary 3.3, pp. 4–5] give restriction, reduction and maximal-cube uniqueness, and discuss contractibility and prove collapsibility (Proposition 4.12, p. 12). These ingredients and the classical model are prior. Our direct finite proofs exploit the common bottom rank via shifted Euler moments and explicit Boolean inversion, not a new shattering-equivalence or Euler theorem. We neither classify all extremizers nor settle the general elimination problem.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/f9567f85a1be982f491178e987a9e5aad3b6b5cb/results/combinatorics/furedi-quinn-level-trace-rank-profile/lean) verifies actual forbidden traces, the sharp size and selected-cut model, cube and origin reductions, Euler moments, inversion and the rank polynomial over any commutative ring. All maximum families have the same literal rank sizes as the printed model for $0\le\ell\le t\le n$. All 17 modules were independently replayed, with 16 standard-only Main axiom reports and no additional mathematical premises.

## AI Usage
OpenAI Dot developed the rank-profile argument, refined the proof and formalized it. Alexey Kravatskiy directed and curated the work.
## AI Reviewers
Independent AI reviewers checked sources, proof and formal correspondence, and replayed the Lean modules. No human peer review is claimed.
## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/43b47c9b2d4a42da8ceeb522f18ce8b115cef7c1/results/combinatorics/furedi-quinn-level-trace-rank-profile/note.pdf) used the common-bottom Euler argument with Taylor congruences. We use a Vandermonde shift and Boolean inversion, justify the selected-cut model and add formal verification. The result is unchanged.

## References

[1] Béla Bollobás, Imre Leader, and Andrew J. Radcliffe. Reverse Kleitman inequalities. *Proceedings of the London Mathematical Society (3)*, 58:153–168, 1989. [doi:10.1112/plms/s3-58.1.153](https://doi.org/10.1112/plms/s3-58.1.153)

[2] Béla Bollobás and Andrew J. Radcliffe. Defect Sauer results. *Journal of Combinatorial Theory, Series A*, 72(2):189–208, 1995. [doi:10.1016/0097-3165(95)90060-8](https://doi.org/10.1016/0097-3165(95)90060-8)

[3] Nicolas Bousquet. [Hitting Sets: VC-Dimension and Multicut](https://perso.liris.cnrs.fr/nbousquet/these.pdf). PhD thesis, Université Montpellier 2, 2013.

[4] Jérémie Chalopin, Victor Chepoi, Shay Moran, and Manfred K. Warmuth. Unlabeled sample compression schemes and corner peelings for ample and maximum classes. *Journal of Computer and System Sciences*, 127:1–28, 2022. [doi:10.1016/j.jcss.2022.01.003](https://doi.org/10.1016/j.jcss.2022.01.003) · [arXiv:1812.02099v1](https://arxiv.org/abs/1812.02099v1)

[5] Zoltán Füredi and János Pach. [Traces of finite sets: extremal problems and geometric applications](https://www.renyi.hu/~furedi/PUBS3/furedi_135_pach_traces.pdf). In *Extremal Problems for Finite Sets*, volume 3 of Bolyai Society Mathematical Studies, pages 251–282. János Bolyai Mathematical Society, 1994.

[6] Zoltán Füredi and F. Quinn. [Traces of finite sets](https://www.renyi.hu/~furedi/PUBS3/furedi_035_quinn_traces.pdf). *Ars Combinatoria*, 18:195–200, 1984.

[7] Christian Kusch and Tamás Mészáros. Shattering-extremal set systems from Sperner families. *Discrete Applied Mathematics*, 276:92–101, 2020. [doi:10.1016/j.dam.2019.07.016](https://doi.org/10.1016/j.dam.2019.07.016) · [arXiv:1710.03165v1](https://arxiv.org/abs/1710.03165v1)

[8] Tamás Mészáros and Lajos Rónyai. Shattering-extremal set systems of small VC-dimension. *ISRN Combinatorics*, 2013:126214, 2013. [doi:10.1155/2013/126214](https://doi.org/10.1155/2013/126214) · [arXiv:1211.0732v1](https://arxiv.org/abs/1211.0732v1)

[9] Shay Moran. Shattering-extremal systems. Master’s thesis, Saarland University, 2012. [arXiv:1211.2980v1](https://arxiv.org/abs/1211.2980v1)
