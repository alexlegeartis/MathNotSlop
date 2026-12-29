# An equational basis for maximal-consistency MTL expansions

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

For every axiomatic extension $L$ of monoidal t-norm based logic, the algebraic semantics of $L_\circ^{\max}$ is a variety. Seven equations, relative to those for $L$, suffice. The term $d(x)=x\wedge\circ x$ preserves joins on the maximal-consistency chains and converts the disjunctive rules into equations. This answers the general question of Coniglio, Esteva and Godo beyond the known BL case.

## The setting

Let $L$ be an axiomatic extension of MTL. Its algebraic semantics is a variety of bounded integral commutative residuated lattices satisfying prelinearity and the equations for the extension. Write $\otimes$ for the monoid operation, $\to$ for its residuum, $\neg x=x\to0$, and $x\leftrightarrow y=(x\to y)\wedge(y\to x)$. The adjunction is


$$
a\otimes b\le c\quad\Longleftrightarrow\quad b\le a\to c.
$$



Coniglio, Esteva and Godo ([arXiv:1307.3667v2](https://arxiv.org/pdf/1307.3667v2#page=13), Definition 4.2, Definition 4.3 and Proposition 4.20) introduce a consistency operation $\circ$ and a maximal-consistency expansion. In algebraic form its consistency axioms are


$$
\circ0=\circ1=1,\qquad x\wedge\neg x\wedge\circ x=0
\tag{1}
$$


and its disjunctive inference rules are


$$
\begin{aligned}
(x\leftrightarrow y)\vee z=1&\ \Longrightarrow\ (\circ x\leftrightarrow\circ y)\vee z=1,\\
(\neg\neg x\wedge(x\to y))\vee z=1&\ \Longrightarrow\ (\circ x\to\circ y)\vee z=1,\\
\neg\neg x\vee z=1&\ \Longrightarrow\ \circ x\vee z=1.
\end{aligned}
\tag{2}
$$


These are the congruence, coherence and maximality rules. They are closed under disjunctive forms, so the semilinearity criterion of the source's Section 2 applies, as in Proposition 4.4 and Proposition 4.20. The logic is algebraizable and complete with respect to its $L_\circ^{\max}$-chains. Every equation valid on those chains therefore holds throughout the equivalent algebraic semantics, by translation of $s=t$ to $s\leftrightarrow t=1$.

In a maximal-consistency chain the operation is uniquely fixed:


$$
\circ x=\begin{cases}1&x=0\text{ or }\neg x=0,\\0&x>0\text{ and }\neg x>0.\end{cases}
\tag{3}
$$


This follows from (1) and the maximality rule at $z=0$, and the operator in (3) satisfies the chain consistency and maximality conditions.

The original authors prove varietal closure for BL extensions. After Proposition 4.20 in the [revised September 2013 preprint, p. 20](https://arxiv.org/pdf/1307.3667v2#page=20), they explicitly ask if the class is a variety in the general case. Their first July 2013 version ends the passage with the BL result only. Section 4 excludes SMTL extensions for the paraconsistent application, while Definition 4.2 allows arbitrary axiomatic extensions of MTL. We prove the latter full generality. Formula (3), rather than exclusion of nontrivial dense elements, fixes the meaning of maximality.

## Theorem and proof

For any such $L$, the class of $L_\circ^{\max}$-algebras is a variety. Over the equations for $L$, an equational basis is (1) together with


$$
\begin{aligned}
d(x\vee y)&=d(x)\vee d(y),\\
d(x\leftrightarrow y)&\le\circ x\leftrightarrow\circ y,\\
d(\neg\neg x\wedge(x\to y))&\le\circ x\to\circ y,\\
d(\neg\neg x)&\le\circ x,
\end{aligned}
\tag{4}
$$


where $d(x)=x\wedge\circ x$ is a term, not a new symbol. Inequalities abbreviate equations $u\wedge v=u$.

**Density facts.** In an integral commutative bounded residuated lattice, $a\le\neg\neg a$, $\neg\neg\neg a=\neg a$, $\neg0=1$, and $\neg1=0$. The first follows by residuating $a\otimes\neg a\le0$; antitonicity of negation and applying the inequality to $\neg a$ give the triple-negation law. Thus the set $D=\{a:\neg a=0\}$ of dense elements is upward closed, with $\neg\neg a\in D$ iff $a\in D$. Also $\neg(a\otimes b)=a\to\neg b$ by adjointness twice, so $D$ is closed under $\otimes$. If $a$ and $a\to b$ are dense then $b$ is dense by $a\otimes(a\to b)\le b$.

Suppose $a\leftrightarrow b$ is dense. Both residuals are dense by upward closure, so $a$ is dense iff $b$ is dense. If $a=0$ then $a\leftrightarrow b=\neg b$ is dense and hence $\neg\neg b=0$, giving $b=0$. Symmetrically, $a=0$ iff $b=0$.

**Validity on chains.** In a nontrivial maximal-consistency chain $d(x)=x$ on $D$ and is zero otherwise. It is increasing and so preserves binary joins. If $d(x\leftrightarrow y)>0$, the preceding density facts and (3) give $\circ x=\circ y$, which proves the first inequality in (4). If $d(\neg\neg x\wedge(x\to y))>0$, then both $\neg\neg x$ and $x\to y$ are dense. Therefore $x$ is dense, and then $y$ is dense. It follows that $\circ x=\circ y=1$, proving the second inequality. Finally $d(\neg\neg x)>0$ implies $x$ is dense and $\circ x=1$, proving the final inequality. In each zero case the inequality is automatic. The trivial chain also satisfies all equations, so the equations hold in the full class by completeness.

**Validity of the rules.** Conversely let any $L$-algebra with $\circ$ satisfy (1) and (4). Definition gives $d(z)\le z$, and normalization gives $d(1)=1$. Whenever $u\vee z=1$, join preservation implies


$$
1=d(1)=d(u)\vee d(z)\le d(u)\vee z\le1.
$$


Thus $d(u)\vee z=1$. If also $d(u)\le v$, then $v\vee z=1$. Apply this observation to each of the three left and right sides of the inequalities in (4), recovering each corresponding implication in (2). The original consistency axioms hold by (1). Hence the algebra belongs to the original quasivariety, proving equality with the proposed equational class. $\square$

There are seven individual equations, counting the two normalization equations separately. The basis is finite *relative* to the equations for $L$, not an absolute finite basis for arbitrary $L$.

## A structural argument

Write $\mathcal K$ for the class of maximal-consistency chains. On these chains $\circ(\neg\neg x)=\circ x$, by (3), extensiveness and triple negation. Any homomorphic image remains a chain and satisfies this identity and (1). In the image, $\neg x=0$ implies $\neg\neg x=1$, so $\circ x=1$; if $x,\neg x>0$, the contradiction equation forces $\circ x=0$. Thus the operation is still maximal. Subalgebras and ultraproducts also preserve the conditions, and $\mathcal K$ is closed under all three operations.

The generated variety is congruence-distributive because it has the lattice majority term. Jónsson's lemma places every nontrivial subdirectly irreducible member in $\mathcal K$. By subdirect representation every member is a subalgebra of a product of maximal-consistency chains and belongs to the source quasivariety. Conversely strong chain completeness puts the source quasivariety into the variety generated by $\mathcal K$. This provides an alternative proof of varietal closure.

## Relation to previous results

The BL case is due to the original authors. Their Proposition 4.18 interdefines *minimal* consistency and the Baaz–Monteiro projection $\Delta$; on involutive chains minimal and maximal coincide. Esteva, Figallo-Orellano, Flaminio and Godo proved in Corollary 3.27 of their 2021 work that several semilinear consistency expansions of distributive **involutive** residuated lattices form the same variety. Gispert, Esteva, Godo and Coniglio, Proposition 4.5(i), 2025, explicitly interdefine maximal consistency and $\Delta$ for Nilpotent Minimum. In these involutive cases $d$ agrees with $\Delta$ on chains; generally it is different, acting identically on the entire dense tail.

Flaminio, Godo and Rivieccio, Definition 4.1 and Proposition 4.12, 2026, introduce broader globally maximal consistency expansions in the proper quasi-Nelson subclass and identify several semilinear expansions there; the globally maximal class need not itself be semilinear. Our result addresses the precise semilinear CEG class throughout MTL, not the separate nonsemilinear maxB questions.

## References

1. M. E. Coniglio, F. Esteva and L. Godo. Logics of formal inconsistency arising from systems of fuzzy logic. *Logic Journal of the IGPL* 22(6), 880–904 (2014). [DOI:10.1093/jigpal/jzu016](https://doi.org/10.1093/jigpal/jzu016); [arXiv:1307.3667v2](https://arxiv.org/abs/1307.3667v2).
2. F. Esteva, A. Figallo-Orellano, T. Flaminio and L. Godo. Logics of formal inconsistency based on distributive involutive residuated lattices. *Journal of Logic and Computation* 31(5), 1226–1265 (2021). [DOI:10.1093/logcom/exab029](https://doi.org/10.1093/logcom/exab029); [author manuscript, Corollary 3.27, p. 23](https://www.iiia.csic.es/media/filer_public/59/c6/59c66538-2db3-4b77-8d64-22f6545d042c/lfi_on_irl-rev.pdf#page=23).
3. J. Gispert, F. Esteva, L. Godo and M. E. Coniglio. On Nilpotent Minimum logics defined by lattice filters and their paraconsistent non-falsity preserving companions. *Logic Journal of the IGPL* 33(3), jzae126 (2025). [DOI:10.1093/jigpal/jzae126](https://doi.org/10.1093/jigpal/jzae126); [institutional author manuscript, Proposition 4.5(i)](https://diposit.ub.edu/server/api/core/bitstreams/a01e32e9-d132-4315-be7e-44dcbda09e7a/content#page=14).
4. T. Flaminio, L. Godo and U. Rivieccio. Recovery operators in quasi-Nelson logic: the prelinear case. *Journal of Logic and Computation* 36(5), exag020 (2026). [DOI:10.1093/logcom/exag020](https://doi.org/10.1093/logcom/exag020); [arXiv:2606.31277v1](https://arxiv.org/pdf/2606.31277v1#page=11).
5. B. Jónsson. Algebras whose congruence lattices are distributive. *Mathematica Scandinavica* 21, 110–121 (1967). [DOI:10.7146/math.scand.a-10850](https://doi.org/10.7146/math.scand.a-10850).

## AI Usage

OpenAI Dot developed both arguments and prepared the exposition.

## AI Reviewers

A separate AI reviewer independently checked the mathematical arguments, exact original question and relevant prior literature.
