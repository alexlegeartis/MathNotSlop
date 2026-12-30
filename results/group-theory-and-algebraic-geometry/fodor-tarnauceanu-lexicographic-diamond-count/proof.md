# Diamond counts need not decrease in lexicographic order (2013)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

We disprove the proposed lexicographic monotonicity of the number of diamonds in subgroup lattices of finite abelian $p$-groups. At order $p^4$, the types $(2,1,1)$ and $(2,2)$ give a strict increase in the diamond count for every prime $p\ge5$. At order $p^6$, the types $(2,2,2)$ and $(3,1,1,1)$ give a strict increase for every prime. These formulas answer the second sentence of Problem 5.2 of Fodor and Tărnăuceanu.

## The question

Let $C_m$ denote the cyclic group of order $m$. A diamond of $X$ is an ordinary five-element sublattice of its subgroup lattice $\mathcal L(X)$ isomorphic to $M_5$, with no convexity requirement. Equivalently, it is determined by three distinct unordered intermediate subgroups whose pairwise intersections are equal and whose pairwise sums are equal. Write $\operatorname{dm}(X)$ for their number.

[Fodor and Tărnăuceanu, Problem 5.2, p. 11 (2013)](https://arxiv.org/pdf/1312.1429v1#page=11) ask the following in the second sentence (paraphrased):

> Is the diamond count strictly decreasing on the types of abelian $p$-groups of fixed order $p^n$, ordered lexicographically?

The corresponding journal question is on [p. 214 (2016)](https://www.anstuocmath.ro/mathematics/ANALE2016VOL2/Fodor_D.G.__Tuarnuauceanu_M..pdf#page=10). We use the decreasing list of positive cyclic exponents padded by zeros to length $n$, with smaller first differing coordinate first, as defined by [Tărnăuceanu (2013), p. 1124](https://emis.de/ft/41011#page=2). The question is whether $\lambda<_{\mathrm{lex}}\mu$ always implies a strict decrease of $\operatorname{dm}$. The separate first sentence concerning minimum and maximum values over groups of prescribed order is not addressed.

## Counting diamonds by sections

For any finite abelian group $S$, let $n_S(X)$ count the sections $K/J\cong S$ with $J\le K\le X$. The source's Lemma 2.2, Eq. (2), Lemmas 2.3–2.4 and Theorem 2.5, Eq. (4) (journal pp. 207–210) give

$$
n_S(X)=\sum_{\substack{T\le X\\T\cong S}}|\mathcal L(X/T)|, \tag{1}
$$

$$
\operatorname{dm}(X)=\sum_{S\ne0} n_{S^2}(X)
\frac{|\operatorname{Aut}(S^2)|}{6|\operatorname{Aut}(S)|}, \tag{2}
$$

where $S^2=S\times S$ and the second sum is over isomorphism types. Indeed, for each $K\le X$, finite abelian self-duality equates the number of subgroups $J$ with $K/J\cong S$ to the number of subgroups $T\le K$ of type $S$. Sum over $K$, exchange sums, and use subgroup correspondence to obtain (1).

Each diamond defines a unique section by its bottom and top. In the section the intermediate subgroups are pairwise complementary. The third, relative to the first two, is the graph of an isomorphism between summands, so the section is of type $S^2$. Conversely such an ordered decomposition and isomorphism determines a diamond. The automorphism group of $S^2$ acts transitively on these decompositions, with stabilizer of order $|\operatorname{Aut}(S)|^2$. There are $|\operatorname{Aut}(S)|$ isomorphisms per decomposition. Each unordered triple is counted six times, proving (2).

The weights of $C_p^2,C_{p^2}^2,C_p^4$ in (2) are respectively

$$
w=\binom{p+1}{3},\qquad p^3w,\qquad
W=\frac{|\mathrm{GL}_4(\mathbb F_p)|}{6|\mathrm{GL}_2(\mathbb F_p)|}.
$$

The first space has $p+1$ lines. Reduction of $\mathrm{GL}_2(\mathbb Z/p^2\mathbb Z)$ modulo $p$ has kernel of order $p^4$; together with $|\operatorname{Aut}(C_{p^2})|=p(p-1)$, this gives the second weight. The general formula for $|\mathrm{GL}_r(\mathbb F_p)|$ gives

$$
W/w=p^4(p^3-1)(p^2+1).
$$

These weights are instances of the source counting and automorphism formulas, in particular Theorem 2.6, and the classical [Hillar–Rhea automorphism formula](https://arxiv.org/abs/math/0605185).

## Counterexamples of order $p^4$

**Theorem 1.** Let $G=C_{p^2}\times C_p^2$ and $H=C_{p^2}^2$. Then $G<_{\mathrm{lex}}H$, but

$$
\operatorname{dm}(G)=(4p^2+4p+3)w,\qquad
\operatorname{dm}(H)=(p^3+p+3)w.
$$

Consequently $\operatorname{dm}(G)<\operatorname{dm}(H)$ whenever $p\ge5$.

**Proof.** Write $\Omega_1(X)=\{x\in X:px=0\}$ in additive notation. The only eligible square section in $G$ is $C_p^2$. Any larger square section would have order $p^4$ and equal $G$, whose cyclic exponents do not occur in pairs. The subgroups of type $C_p^2$ are the planes of the three-dimensional $\Omega_1(G)$. Of these, $p+1$ contain the distinguished line $pG$ and $p^2$ do not. Their quotients have type $C_p^2$ and $C_{p^2}$ respectively, with $p+3$ and three subgroups. Formula (1) gives

$$
n_{C_p^2}(G)=(p+1)(p+3)+3p^2=4p^2+4p+3.
$$

Multiplying by $w$ proves the count for $G$.

For $H$, the only subgroup of type $C_p^2$ is $\Omega_1(H)=pH$, with quotient $C_p^2$. The only other eligible square section is $H$ itself. Thus the two contributions are $(p+3)w$ and $p^3w$. The type order is $(2,1,1,0)<_{\mathrm{lex}}(2,2,0,0)$, yet

$$
\operatorname{dm}(H)-\operatorname{dm}(G)=pw(p^2-4p-3)>0
$$

whenever $p\ge5$. At $p=5$ the counts are $2460<2660$. The count for the rank-two group $H$ is also a special case of the source's Theorem 3.2 (journal p. 212). $\square$

## Counterexamples for every prime

**Theorem 2.** Put $A=C_{p^2}^3$, $B=C_{p^3}\times C_p^3$, $Q=p^2+p+1$, and $L=4p^2+3p+5$. Then

$$
\begin{aligned}
\operatorname{dm}(A)&=Qw(L+3p^5),\\
\operatorname{dm}(B)&=Qw[L+p^2(3p+5)]+3W.
\end{aligned}
$$

Although $A<_{\mathrm{lex}}B$, their difference is positive for every prime:

$$
\operatorname{dm}(B)-\operatorname{dm}(A)
=Qw[3p^3(p-1)(p^3-1)+5p^2]>0.
$$

**Proof.** First let $D=C_{p^2}\times C_p^2$ and $E=C_{p^3}\times C_p$. Their subgroup counts are

$$
|\mathcal L(D)|=L,\qquad |\mathcal L(E)|=3p+5.
$$

To count subgroups of $D$, set $\Omega=\Omega_1(D)$. Its dimension is three, so there are $2+2Q$ subspaces. Any subgroup $U$ not contained in $\Omega$ maps onto $D/\Omega\cong C_p$, and $K=U\cap\Omega$ contains the line $pD$. Conversely each lift of a fixed generator of $D/\Omega$ modulo $K$ gives a different subgroup by adjoining that lift to $K$. For fixed $K$ of dimension $d$, there are $p^{3-d}$ lifts. For $d=1,2,3$ there are $1,p+1,1$ choices of $K$, respectively, giving

$$
|\mathcal L(D)|=2+2Q+p^2+p(p+1)+1=L.
$$

For $E$, project to the cyclic factor $C_{p^3}$. If the kernel is the whole second factor, each of the four possible images gives one subgroup. With zero kernel these are graphs of homomorphisms from an image of order $p^i$ into $C_p$, with one choice at $i=0$ and $p$ choices at each $i=1,2,3$. This proves the second auxiliary count.

Every section of $A$ has rank at most three and exponent at most $p^2$, leaving only $C_p^2$ and $C_{p^2}^2$ as nontrivial square types. The $Q$ elementary planes in $pA$ all have quotient $D$ by lifting suitable linear automorphisms modulo $p$. Consequently $n_{C_p^2}(A)=QL$.

Now regard $A$ as $R^3$ with $R=\mathbb Z/p^2\mathbb Z$. A subgroup free of rank two has a basis whose reductions modulo $p$ are independent; a nontrivial dependence modulo $p$, multiplied by $p$, would contradict freeness. Complete these reductions to a basis and lift the third vector to obtain an $R$-basis of $A$. Thus every such subgroup is a free summand. There are $Q$ possible reduced planes. For a fixed plane choose a splitting $R^3=R^2\oplus R$ lifting it; projection to $R^2$ restricts to an isomorphism since its reduction is invertible. Every lift of the plane is the graph of a map $R^2\to pR$, of which there are $p^2$. The quotient is cyclic of order $p^2$. Therefore $n_{C_{p^2}^2}(A)=3Qp^2$. Formula (2) proves the first count.

In $B$, the multiplication-by-$p$ image is cyclic, as in every section. A square $S^2$ can therefore occur only if $S$ is elementary abelian: otherwise its image under $p$ has rank at least two. Rank at most four leaves $C_p^2,C_p^4$ as the only eligible square types.

In the four-dimensional $\Omega_1(B)$ let $Z=p^2B$, a line. The $Q$ planes containing $Z$ have quotients of type $D$. Each plane missing $Z$ projects isomorphically to a plane of $\Omega_1(B)/Z$, and each projected plane has $p^2$ graph lifts into $Z$. Their quotients have order $p^4$ and exponent $p^3$, so are of type $E$. It follows that

$$
n_{C_p^2}(B)=QL+p^2Q(3p+5).
$$

The unique elementary rank-four subgroup is $\Omega_1(B)$ with cyclic quotient of order $p^2$, giving $n_{C_p^4}(B)=3$. Formula (2) proves the second count.

The type order is $(2,2,2,0,0,0)<_{\mathrm{lex}}(3,1,1,1,0,0)$. Since $W/(Qw)=p^4(p-1)(p^2+1)$,

$$
\begin{aligned}
\frac{\operatorname{dm}(B)-\operatorname{dm}(A)}{Qw}
&=p^2(3p+5)-3p^5+3p^4(p-1)(p^2+1)\\
&=3p^3(p-1)(p^3-1)+5p^2>0.
\end{aligned}
$$

At $p=2$, for example, the counts are $861<2177$. $\square$

## Related Work

The section count and primary-diamond weight are due to Fodor and Tărnăuceanu (2013/2016), and classical finite abelian subgroup and automorphism counts are due to [Birkhoff (1935)](https://doi.org/10.1112/plms/s2-38.1.385) and [Hillar–Rhea (2007)](https://doi.org/10.1080/00029890.2007.11920485). The original source even computes weights 8 and 560 in its worked example $C_2\times C_4^3$ of order 128 (journal pp. 212–213); the order-64 comparison above uses different groups. The present results are explicit strict increases, not a new general enumeration method.

The analogous Problem 5.2 of [Tărnăuceanu and Fodor (2013), p. 111](https://inf.ucv.ro/~ami/index.php/ami/article/download/470/440#page=6) concerns the number $cs_2$ of **convex** length-two sublattices, not the ordinary $M_5$ count. [Tărnăuceanu and Tóth (2017)](https://arxiv.org/abs/1507.00532v2) count subgroups of a given exponent, a different invariant. Neither of these questions is addressed here. Both counterexample families answer the same lexicographic question; neither asserts an extremal classification.

## AI Usage

OpenAI Dot developed the counterexample families and the counting proofs.

## AI Reviewers

Two separate OpenAI Dot agents independently reviewed the exact source question, proof and related literature. Both also checked the small-prime counts by direct finite subgroup enumeration.

## Reference to the original question

Dan Gregorian Fodor and Marius Tărnăuceanu, *On the number of diamonds in the subgroup lattice of a finite abelian group*, [arXiv:1312.1429v1](https://arxiv.org/abs/1312.1429v1), 5 December 2013, p. 11, Problem 5.2, second sentence. Analele Științifice ale Universității Ovidius Constanța, Seria Matematică 24(2), 205–215, 2016, p. 214. [DOI:10.1515/auom-2016-0037](https://doi.org/10.1515/auom-2016-0037).
