# Weak orderability of feebly compact Hausdorff spaces with weak selections (2018)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

Every feebly compact Hausdorff space admitting a continuous weak selection is weakly orderable. An open-set refinement argument proves productive feeble compactness without ambient regularity. Applying it to comparison rectangles separated by the coarser selection topology gives selection-local uniformity, which implies weak orderability. This answers Motooka's Question 4.2.

## The question

Let $(X,\tau)$ be Hausdorff and feebly compact. A weak selection is a map $\sigma:\mathcal F_2(X)\to X$ satisfying $\sigma(F)\in F$ on the space of nonempty subsets of cardinality at most two, endowed with the Vietoris topology. Feeble compactness means that every locally finite family of nonempty open sets is finite. A space is weakly orderable if some linear order on its underlying set has order topology contained in $\tau$.

Motooka proved weak orderability for countably compact Hausdorff spaces and suborderability for feebly compact regular spaces [1, Theorems 1.5 and 4.1]. [Question 4.2, p. 128](https://topology.nipissingu.ca/tp/reprints/v53/tp53009.pdf#page=7) asks:

> Is every feebly compact space with a continuous weak selection weakly orderable?

The same question appears as Question 4.7 of the [2019 Japanese exposition](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/2110-13.pdf#page=5). We prove the assertion without regularity.

Assume henceforth that $\sigma$ is a continuous weak selection. For distinct $a,b\in X$, write $a\prec b$ if $\sigma(\{a,b\})=a$. Exactly one of $a\prec b$ and $b\prec a$ holds; transitivity is not assumed. For subsets $A,B$, write $A\prec B$ when $a\prec b$ for all $a\in A,b\in B$. By continuity of $\sigma$ and Hausdorffness, whenever $a\prec b$ there exist disjoint open neighborhoods $P\ni a,Q\ni b$ with $P\prec Q$. Indeed, take disjoint neighborhoods of the two points and refine using continuity of $\sigma$ in a basic Vietoris neighborhood of $\{a,b\}$. In particular both strict rays with a fixed endpoint are open.

A point clusters a sequence $(E_n)$ of sets if each neighborhood meets infinitely many $E_n$. Feeble compactness is equivalent to every sequence of nonempty open sets having a cluster point: a sequence without one would be locally finite and each member would occur only finitely many times, hence would give an infinite locally finite family. Conversely, enumerate a countable subfamily of an infinite locally finite family. If a sequence of nonempty open sets has a unique cluster point $x$, every open neighborhood of $x$ meets all sufficiently late members. Otherwise a subsequence missing the neighborhood would have a cluster point in its closed complement.

## Proof

**Lemma 1.** For every sequence $(E_n)$ of nonempty open subsets of $X$, there exist strictly increasing indices $n_i$, nonempty open sets $W_i\subset E_{n_i}$, and $x\in X$ such that each neighborhood of $x$ meets all sufficiently late $W_i$.

*Proof.* Maintain infinitely many indices $n$ and nonempty open refinements $E'_n\subset E_n$, initially $E'_n=E_n$. If the current sequence has a unique cluster point, enumerate the remaining indices increasingly and finish by the preceding observation, discarding any previously selected finitely many sets.

Otherwise take distinct cluster points $a\prec b$ and disjoint neighborhoods $P\ni a,Q\ni b$ satisfying $P\prec Q$. Choose a current index $n_i$ for which $E'_{n_i}$ meets $P$, and set $W_i=E'_{n_i}\cap P$. Retain only indices $n>n_i$ for which $E'_n\cap Q\ne\varnothing$ and replace $E'_n$ by $E'_n\cap Q$. Infinitely many remain. All subsequent refinements lie in $Q$ and thus follow $W_i$ in the comparison relation.

If the procedure continues indefinitely, $W_i\prec W_j$ for $i<j$. Suppose two distinct points $x\prec y$ cluster the resulting sequence. Choose neighborhoods $U\ni x,V\ni y$ with $U\prec V$. There exist $i<j$ and points $v\in W_i\cap V$, $u\in W_j\cap U$. Then $v\prec u$ by the construction, but $u\prec v$ by the choice of neighborhoods. This is impossible. Feeble compactness supplies a cluster point, so it is unique and the eventual-meeting property follows. $\square$

This adapts the refinement of García-Ferreira and Sanchis [3, Lemmas 2.1–2.2]. The distinction is that eventual meeting, not eventual inclusion, suffices; the conclusion gives sequential feeble compactness in the terminology of Alas, Martínez-Cadena and Wilson [8, Section 2].

**Lemma 2.** For every feebly compact space $Y$, the product $X\times Y$ is feebly compact.

*Proof.* Given a sequence of nonempty open subsets of $X\times Y$, choose nonempty rectangles $A_n\times B_n$ inside its members. Apply the first lemma to $(A_n)$, yielding $n_i,W_i$ and $x$. Some $y\in Y$ clusters $(B_{n_i})$. For every neighborhood rectangle $U\times V$ of $(x,y)$, infinitely many $B_{n_i}$ meet $V$ and all sufficiently late $W_i$ meet $U$. Hence infinitely many $W_i\times B_{n_i}$ meet $U\times V$. This proves the claim. $\square$

**Lemma 3.** Suppose $\tau'\subset\tau$ is a regular topology on $X$. For every $\tau'$-neighborhood $U$ of $x$ there exists a $\tau$-neighborhood $V\subset U$ of $x$ such that for every $p\notin U$, either $p\prec V$ or $V\prec p$.

*Proof.* Suppose the conclusion fails. We may take $U$ open in $\tau'$, since validity for a smaller neighborhood would imply validity for the original one. By regularity choose $\tau'$-open $A,B$ with

$$
x\in A\subset\overline A^{\tau'}\subset B\subset\overline B^{\tau'}\subset U.
$$

Set $V_0=A$. Recursively choose $p_n\notin U$ and $y_n\in V_n$ whose comparison is opposite to that of $p_n$ and $x$. By comparison openness, choose nonempty $\tau$-open neighborhoods $P_n$ of $p_n$, $H_n$ of $y_n$, and $V_{n+1}$ of $x$ such that

$$
P_n\subset X\setminus\overline B^{\tau'},\qquad H_n\subset V_n,\qquad V_{n+1}\subset V_n.
$$

They can be chosen to satisfy either $P_n\prec H_n$ and $V_{n+1}\prec P_n$, or the reverse comparisons. To see the simultaneous choice, intersect the two comparison neighborhoods of $p_n$ and the specified open complement, and restrict the other neighborhoods to $V_n$. Pass to an infinite set $I$ of indices on which the direction is the same; reversing the relation throughout if necessary, take $P_n\prec H_n$ and $V_{n+1}\prec P_n$ for $n\in I$.

The previous lemma implies that $X^2$ is feebly compact. Let $(u,v)$ cluster the sequence of rectangles $P_n\times H_n$, $n\in I$. We have $u\notin B$ and $v\in\overline A^\tau\subset\overline A^{\tau'}\subset B$, so $u\ne v$ and $v\notin P_n$ for any $n$. Since $P_n\prec H_n$, comparison openness implies $u\prec v$; the reverse relation would supply a neighborhood rectangle with every comparison reversed.

Fix $n\in I$ and $p\in P_n$. For $m\in I$, $m>n$, we have $H_m\subset V_m\subset V_{n+1}$, so $H_m\prec p$. The point $v$ clusters these later $H_m$ and differs from $p$. Openness of the strict ray therefore gives $v\prec p$: if $p\prec v$, an open neighborhood of $v$ would miss the entire tail. Consequently $v\prec P_n$ for every $n\in I$. Since $u$ clusters the $P_n$ and $u\ne v$, the same reasoning yields $v\prec u$, contradicting $u\prec v$. $\square$

**Theorem.** Every feebly compact Hausdorff space admitting a continuous weak selection is weakly orderable.

*Proof.* Let $\tau_\sigma$ be the topology generated by both strict rays. It is regular by Gutev and Nogura [5, Corollary 2.3]; indeed it is Tychonoff [6, Theorem 2.7]. Ray openness gives $\tau_\sigma\subset\tau$. Lemma 3 with $\tau'=\tau_\sigma$ proves precisely $(\tau_\sigma,\tau)$-local uniformity. Motooka and Yamauchi's characterization [7, Theorem 3.1], also quoted in the question paper as Theorem 2.5, implies weak orderability. The empty and singleton cases are immediate. $\square$

## Related work

The product theorem for Tychonoff spaces is due to García-Ferreira and Sanchis [3, Theorem 2.3]. Artico, Marconi, Pelant, Rotter and Tkachenko [4, Lemma 1.3] use comparison rectangles and regular shrinking to derive local uniformity. Motooka [1, Lemma 3.1] already combines a coarser regular topology with opposite comparisons in the countably compact case. Our use of eventual meetings, rather than eventual containment, removes regularity from the product argument. In the local-uniformity argument, the coarser regular topology separates the two cluster coordinates, while the finer topology provides comparison rectangles whose closures need not satisfy the nested-neighborhood constraints. These changes establish the missing general case. The ordering characterization itself is not new.

Gutev's survey [9] distinguishes the pseudocompact completely regular and countably compact cases. The present result concerns feeble compactness in arbitrary Hausdorff spaces; it does not assert that the original topology is regular or suborderable, nor that ordinary pseudocompactness in a nonregular space suffices.

## References

1. K. Motooka. [Weak selections and countable compactness](https://topology.nipissingu.ca/tp/reprints/v53/tp53009.pdf). *Topology Proceedings* 53 (2019), 123–129. Electronically published 8 September 2018.
2. K. Motooka. [Weak selections and countable compactness (Japanese)](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/2110-13.pdf). *RIMS Kôkyûroku* 2110 (2019), 93–98.
3. S. García-Ferreira and M. Sanchis. [Weak selections and pseudocompactness](https://doi.org/10.1090/S0002-9939-04-06872-8). *Proceedings of the American Mathematical Society* 132 (2004), 1823–1825.
4. G. Artico, U. Marconi, J. Pelant, L. Rotter, and M. Tkachenko. [Selections and suborderability](https://doi.org/10.4064/fm175-1-1). *Fundamenta Mathematicae* 175 (2002), 1–33.
5. V. Gutev and T. Nogura. A topology generated by selections. *Topology and its Applications* 153 (2005), 900–911.
6. M. Hrušák and I. Martínez-Ruiz. [Spaces determined by selections](https://doi.org/10.1016/j.topol.2009.06.016). *Topology and its Applications* 157 (2010), 1448–1453.
7. K. Motooka and T. Yamauchi. [Another proof of a theorem of van Mill and Wattel on weak selections](https://doi.org/10.4064/cm7214-9-2017). *Colloquium Mathematicum* 152 (2018), 165–173.
8. O. T. Alas, J. A. Martínez-Cadena, and R. G. Wilson. [On sequential and selective feeble compactness](https://math.uh.edu/~hjm/Vol44-3.html). *Houston Journal of Mathematics* 44 (2018), 1063–1079.
9. V. Gutev. [Extension of hyperspace selections](https://arxiv.org/abs/2310.19085). arXiv:2310.19085 (2023).

## AI Usage

OpenAI Dot developed the proof and exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, mathematical proof and related literature.
