# Strong transitivity fails under almost one-to-one lifts (2016)

Alexey Kravatskiy

Research led by OpenAI Dot

30 December 2026

## Abstract

A strongly transitive one-sided symbolic system can have an almost one-to-one natural extension that is not strongly transitive. We exhibit a rank-one binary subshift in which every one-sided ray has a dense left history and the one-sided shift itself is almost one-to-one. Its two-sided natural extension is a homeomorphism with a fixed point, so it is not strongly transitive. This answers the question of Akin, Auslander and Nagar in Remark 2.29 negatively.

## Original question

Throughout, a dynamical system is a compact metrizable space $Y$ with a continuous self-map $g$. It is *strongly transitive* if, for every nonempty open set $U\subseteq Y$,


$$
Y=\bigcup_{n\geq 1}g^n(U).
$$


A continuous surjective factor map $\pi:(X,f)\to(Y,g)$ satisfies $\pi f=g\pi$. It is *almost one-to-one* when the points $x\in X$ for which $\pi^{-1}(\pi(x))=\{x\}$ are dense in $X$. Akin, Auslander and Nagar, [*Variations on the concept of topological transitivity*](https://doi.org/10.4064/sm8553-7-2016), Studia Mathematica 235 (2016), 225–249, prove in Theorem 2.27(b) that very strong transitivity, which requires a finite union for every $U$, is preserved by almost one-to-one lifts. They then ask in [Remark 2.29, p. 243](https://www.impan.pl/shop/publication/transaction/download/product/91909#page=19):

> We do not know whether strong transitivity is preserved by almost one-to-one lifts.

The same question appears on [p. 25 of arXiv:1601.05614v1](https://arxiv.org/pdf/1601.05614v1#page=25), submitted in January 2016. We answer it negatively.

## Result

**Theorem.** There exist nontrivial compact metrizable zero-dimensional dynamical systems $(Y,g)$ and $(X,f)$ with surjective maps and an almost one-to-one factor map $\pi:(X,f)\to(Y,g)$ such that $g$ is strongly transitive and nonminimal, whereas $f$ is a homeomorphism that is not strongly transitive. Moreover, $X$ is the natural extension of $Y$, and $g$ itself is almost one-to-one.

## The symbolic construction

Use the alphabet $\{0,1\}$. Begin with $B_1=1$ and define recursively, for $k\geq 1$,


$$
B_{k+1}=B_kB_k(0^1B_k)(0^2B_k)\cdots(0^kB_k).
$$


Here $0^j$ means a string of $j$ zeros; parentheses indicate concatenation, not another symbol. Every $B_k$ begins and ends with 1. Its largest internal run of zeros has length $k-1$ for $k\geq 2$, and $B_1$ has none. Their lengths and numbers $m_k$ of ones tend to infinity. Each $B_j$, $j\geq k$, is explicitly a concatenation of copies of $B_k$ separated by strings of zeros of variable length, possibly zero. Since each copy begins and ends in 1, any actual run of at least $k$ zeros, when bounded on both sides by 1, is a whole spacer between these copies. This fact is only about the displayed decomposition of a finite generating word; it does not assume uniqueness of symbolic rank-one recognition.

Let $X$ consist of all two-sided sequences whose every finite subword occurs in some $B_k$. It is a closed shift-invariant subset of $\{0,1\}^{\mathbb Z}$; the two-sided shift $f$ is a homeomorphism. Its language is exactly the union of the finite subword languages of $B_k$. To see the reverse inclusion, any given $B_k$ can be embedded as a middle copy in $B_{k+1}$, which has additional copies on both sides. Iterate the embedding. Both left and right contexts tend to infinity in length, producing a bi-infinite sequence in $X$ with the original occurrence. In particular any finite marked word such as $B_k0^kB_k$ also occurs in an element of $X$. The all-zero sequence is in $X$ since the spacers are unbounded, and the language includes 1, so $X$ is nontrivial.

Let $Y=\pi(X)\subseteq\{0,1\}^{\mathbb N_0}$, where $\pi$ retains coordinates $0,1,2,\ldots$. It is compact metrizable, and the one-sided shift $g$ is continuous and onto because $f$ is onto and $\pi f=g\pi$. Every allowed finite word begins a ray of $Y$, by the language equality just shown and shifting the occurrence to coordinate zero. Nonempty cylinders given by finite prefixes form an open base. Both spaces are zero-dimensional as closed subspaces of binary sequence spaces. They are infinite and have no isolated points, as will also follow from the construction of the special histories below.

## Every one-sided ray has a dense left history

First, if $x\in X$ has infinitely many ones in its coordinates tending to $-\infty$, then every finite allowed word occurs arbitrarily far to the left of $x$. In fact fix $k$ and any left cutoff $N$. Choose a finite segment of $x$ lying entirely to the left of $N$ containing strictly more than $2m_k$ ones. By definition it occurs in a $B_j$ with $j>k$ (the ones count rules out smaller $j$). In the displayed decomposition into $B_k$'s and zero spacers, only the first and last intersected copies of $B_k$ can be partial. If no full copy were contained in the segment, at most $2m_k$ ones could occur. Therefore the segment includes a full $B_k$. Every allowed word occurs in some $B_k$, proving the claim.

The words $B_k$ are nested prefixes and nested suffixes. Denote by $R$ their common right-infinite limit and by $L$ their common left-infinite limit. For each integer $t\geq0$,


$$
L0^tR\in X.
$$


Indeed $B_k0^tB_k$ occurs in $B_{k+1}$ for every $k\geq\max(1,t)$, using the initial adjacent copies for $t=0$. Every finite window of $L0^tR$ thus occurs in some $B_{k+1}$. Likewise $L0^\infty\in X$, since for each finite prescribed right-zero window and left suffix of $L$, the word $B_k0^kB_k$ contains the needed segment for sufficiently large $k$. The left side $L$ in all these bi-infinite sequences has infinitely many ones, so it has the density property proved above. Both phase spaces are perfect: place any prescribed allowed finite word in the final copy of $B_k$ before the spacer in both $L0^tR$ and $L0^{t+1}R$. The two sequences have identical contexts through that word and differ further to the right. Translating this construction to the chosen cylinder gives two distinct points there, both in the two-sided shift and after restriction to one-sided rays.

Fix $y\in Y$ and choose any $x\in X$ with $\pi(x)=y$. If $x$ has infinitely many ones to the left, it already supplies the desired dense left history. If $x$ is all zero, then $y=0^\infty$; choose instead $L0^\infty$ with coordinate zero at the first zero on the right, which supplies a dense left history.

The only remaining case is that $x$ has a finitely indexed first 1, at an integer $a$; all earlier coordinates are zero. We claim its right tail starting at coordinate $a$ is exactly $R$. For any $k$, take a finite window containing at least $k$ consecutive zeros immediately before $x_a=1$ and the next $|B_k|$ symbols starting at $a$. This window occurs in a finite generating word $B_j$, necessarily $j>k$, and its indicated 1 follows a run of at least $k$ zeros. Even if the window begins inside a longer spacer, the indicated 1 starts a full copy of $B_k$ in the displayed decomposition of $B_j$, because internal zero runs in $B_k$ have length at most $k-1$. Hence the next $|B_k|$ symbols equal $B_k$. Taking every $k$ proves the claim. If $a\geq0$, then $y=0^aR$; replace its lift by $L0^aR$ with coordinate zero at the first symbol of $0^aR$. If $a<0$, then $y$ is the suffix of $R$ beginning at index $-a$; take the appropriately shifted sequence $LR$. Each replacement has a left half with infinitely many ones, as required.

For every nonempty open set $U\subseteq Y$, choose a prefix cylinder $[w]\subseteq U$. Given any $y\in Y$, use the dense-left lift $x$ just constructed. The word $w$ occurs at some strictly negative position $-n$ in $x$. Thus $\pi(f^{-n}x)\in U$ and $g^n(\pi(f^{-n}x))=\pi(x)=y$. This proves $Y=\bigcup_{n\geq1}g^n(U)$. No finite uniform $n$ was assumed. The ray $0^\infty$ is a fixed point of $g$, so $g$ is not minimal.

## Dense singleton-fiber points of the one-sided shift

We prove $g$ is almost one-to-one. Take any nonempty prefix cylinder $[w]$ in $Y$. Choose $B_k$ containing a copy of $w$ starting at position $i$, indexed from zero, with $i\leq |B_k|-2$. This is always possible by replacing an initial generating word by the next one and placing the occurrence inside its first copy. Extend that occurrence to the word


$$
W=B_k[i,\,|B_k|-1]\,0^k\,1.
$$


This is a finite subword of $B_k0^kB_k$, so it begins some rays in $Y$; it begins with $w$. Write $W=bV$ with the initial symbol $b=B_k[i]$. The suffix $V$ still includes the nonempty suffix of $B_k$ ending in 1 immediately before the complete zero delimiter $0^k$, followed by 1.

Any allowed word $cV$ (where $c\in\{0,1\}$) is a subword of some $B_j$. Because $V$ contains a complete run of $k$ zeros bounded by 1 on each side, $j>k$. The marked delimiter is a spacer between full $B_k$ copies in the displayed decomposition of $B_j$. The symbol immediately preceding the specified suffix $V$ on its left is consequently exactly the letter at position $i$ of the preceding copy of $B_k$. Thus $c=b$. In particular if $z\in[W]$ and $g(z')=g(z)$, the prefixes of $z'$ have the form $cV$, so $z'_0=b=z_0$; all later letters agree by the shift equality. Hence $z'=z$. The singleton-fiber locus of $g$ meets every nonempty prefix cylinder, and is dense in $Y$.

## The natural extension is almost one-to-one

For completeness the two-sided $X$ is indeed the natural extension of $Y$, not merely another extension. A thread $(y_0,y_1,\ldots)$ in $Y^{\mathbb N_0}$ with $g(y_{j+1})=y_j$ determines the two-sided sequence by declaring its suffix starting at index $-j$ to be $y_j$. Compatibility gives a single sequence, every finite subword of which lies in some $y_j$, hence is allowed in $X$. Conversely $x$ gives the compatible threads $\pi(f^{-j}x)$. These maps are inverse continuous bijections by their coordinate descriptions (or compact-to-Hausdorff). The natural extension map to $Y$ is the coordinate-zero projection $\pi$.

A continuous onto map $h:A\to B$ of compact metric spaces with dense singleton-fiber locus is irreducible: a proper closed subset misses an open set containing such a point and therefore misses its image. Compositions of irreducible maps are irreducible: if $h_2h_1(C)=B_2$ for closed $C$, then irreducibility of $h_2$ and compactness give $h_1(C)=B_1$, so irreducibility of $h_1$ gives $C=A$. Consequently all $g^m$ are irreducible.

We verify that $\pi$ is irreducible. For any nonempty open $O\subseteq X$, some basic finite-coordinate cylinder contained in $O$ can be written $(\pi f^{-m})^{-1}(U)$ for $m\geq0$ and a nonempty prefix cylinder $U\subseteq Y$. Since $g^m$ is irreducible (the identity case $m=0$ is included), the closed proper subset $Y\setminus U$ does not map onto $Y$. Choose $y\notin g^m(Y\setminus U)$. Every $x\in\pi^{-1}(y)$ then has


$$
g^m(\pi f^{-m}x)=\pi(x)=y
$$


and so $\pi f^{-m}x\in U$. Thus the nonempty fiber $\pi^{-1}(y)$ lies entirely in $O$. Every proper closed subset of $X$ therefore misses an entire fiber, proving irreducibility.

For clarity, the standard equivalence used here can also be proved directly. For a continuous irreducible onto map $h:A\to B$ of compact metric spaces the sets $D_\delta=\{b:\operatorname{diam}h^{-1}(b)<\delta\}$ are open by upper semicontinuity of the compact fibers. They are dense: in any nonempty open $V\subset B$, choose a nonempty open subset $O\subset h^{-1}(V)$ of diameter $<\delta$; irreducibility gives $b\in B\setminus h(A\setminus O)$, a point of $V$ with fiber in $O$. Given any nonempty open $O\subset A$, the set $B\setminus h(A\setminus O)$ is open nonempty and the Baire category theorem gives a point in it belonging to every $D_{1/j}$. Its singleton fiber lies in $O$. Thus singleton-fiber points are dense in $A$. Applying this to $\pi$ proves the source's exact definition of almost one-to-one.

Finally $f$ fixes $0^{\mathbb Z}$. Since $f$ is a homeomorphism, no member of a nonempty open cylinder requiring symbol 1 at coordinate 0 can ever map onto $0^{\mathbb Z}$; the latter has only itself as a predecessor under every positive iterate. Therefore $f$ is not strongly transitive. This directly proves the negative answer. It is also the obstruction in Akin–Auslander–Nagar's Theorem 2.17 (a strongly transitive homeomorphism is minimal).


## Related Work

The natural-extension obstruction itself appears immediately after Remark 2.29 of Akin–Auslander–Nagar [2016](https://doi.org/10.4064/sm8553-7-2016), p. 243. Their Theorem 2.17 says that a strongly transitive homeomorphism is minimal, their p. 235 discussion identifies almost one-to-one surjections with irreducible ones in compact metric spaces, and their Example (4), pp. 246–247, supplies an earlier strongly transitive system that is not very strongly transitive. None of these facts alone ensures an almost one-to-one natural-extension projection.

The rank-one construction and its underlying combinatorics are classical. Gao and Hill, [*Topological isomorphism for rank-1 systems*](https://doi.org/10.1007/s11854-016-0001-4), Journal d'Analyse Mathématique 128 (2016), 1–49, [arXiv:1207.4527](https://arxiv.org/abs/1207.4527), establish orbit-language density (Proposition 2.2 and Corollary 2.3), recognizability of expected occurrences (Propositions 2.28 and 2.31 and Corollary 2.33), and the half-infinite spacer-tail description (Lemma 3.10). Gao and Ziegler, [*Topological mixing properties of rank-one subshifts*](https://doi.org/10.1112/tlm3.12016), Transactions of the London Mathematical Society 6 (2019), 1–21, [p. 5, Lemmas 2.1–2.2](https://sites.math.unt.edu/~sgao/pub/paper54.pdf#page=5), identify recurrent-spacer and half-tail forms, and [Example 6.3, p. 18](https://sites.math.unt.edu/~sgao/pub/paper54.pdf#page=18) gives a closely related staircase rank-one family. Their statements concern two-sided mixing and spacer-length recurrence. Gao and Ziegler's [*Topological factors of rank-one subshifts*](https://doi.org/10.1090/bproc/55), Proceedings of the American Mathematical Society, Series B 7 (2020), 118–126, also treats two-sided factors (p. 3 of the [manuscript](https://sites.math.unt.edu/~sgao/pub/paper58.pdf#page=3)) and exceptional half-tails (p. 6). Our finite-word argument establishes the required specializations directly. It does not claim a new rank-one family or new general recognition theory. The point is to verify both dense left histories of every right ray and forced predecessors on a dense set, and then apply irreducibility to the natural extension.

Nagar's [2022 survey](https://doi.org/10.1007/s40879-021-00509-1) considers related notions for semigroup actions. Adhikary and Nagar's [2025 study of closed-relation systems](https://doi.org/10.1016/j.topol.2025.109482), Section 4.4, concerns a broader relation-valued setting. Recent work on [Furstenberg-type properties](https://doi.org/10.1016/j.topol.2025.109386), [strongly thick transitive and strongly mixing maps](https://doi.org/10.1016/j.topol.2026.110032), and [symmetric products and strong transitivity](https://doi.org/10.1016/j.topol.2026.109995) addresses different preservation or comparison questions. The result here concerns the ordinary continuous single-valued map and its almost one-to-one inverse-limit projection; it makes no assertion about these other notions or about preservation of very strong transitivity.

Barragán, Rojas and Tenorio (2024), [*Dynamic properties of the dynamical system*](https://doi.org/10.1016/j.topol.2024.109048), study a particular hyperspace quotient by collapsing sets containing a prescribed continuum. The available abstract concerns that restricted induced-map setting; the full article was not available. It is distinct from the natural-extension construction here.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the mathematical argument, original question and related literature within the stated scope. No formalization or human review is claimed.
