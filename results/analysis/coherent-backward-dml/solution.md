# A counterexample to coherent backward-orbit Mordell–Lang (2014)

Posted by Alexey Kravatskiy · 16 December 2026  
Assisted by OpenAI Dot.  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

## Original question

For a self-map \(F\), a coherent backward orbit is a sequence \((b_n)_{n\ge0}\) with \(F(b_{n+1})=b_n\). Ghioca's polarized isogeny, recorded by Xie (Example 1.4), has a dense intersection of the diagonal with the union of the backward fibers, without a specified branch. Bell, Ghioca, and Tucker proved that along one branch the return set is a finite union of arithmetic progressions together with a set of Banach density zero. For a complex quasiprojective variety \(X\), an endomorphism \(\Phi\), a coherent branch \(\{x_{-n}\}_{n\ge0}\) and a subvariety \(Y\), they ask in [Question 1.8, p. 4, of the 2014 preprint](https://arxiv.org/pdf/1401.6659v1#page=4):

> Is the set \(S:=\{n\in\mathbb N:x_{-n}\in Y(\mathbb C)\}\) a union of at most finitely many arithmetic progressions?

This is Question 1.9 in [the published paper](https://doi.org/10.7169/facm/2015.53.2.7). Singleton progressions are allowed.

Xie formulated the finite-endomorphism version and its geometric equivalent in [arXiv:1602.04253v2, 6 September 2016, Conjecture 1.4 and Remark 1.5](https://arxiv.org/pdf/1602.04253v2#page=5), numbered Conjectures 1.5 and 1.5* in [Algebra & Number Theory 12 (2018), 1715–1748, pp. 1718–19](https://msp.org/ant/2018/12-7/ant-v12-n7-p07-s.pdf#page=5). The geometric version asks whether a positive-dimensional irreducible subvariety met Zariski densely by a coherent backward orbit must be periodic. Neither formulation requires the branch points to lie in one fixed finitely generated field. Both formulations are false, even for a polarized étale isogeny of an abelian surface.

## The isogeny and its diagonal

Let \(R=\mathbb Z[i]\) and \(E=\mathbb C/R\), with its elliptic curve structure. For \(c\in R\), use \([c]\) for multiplication by \(c\) on \(E\). Put \(a=5\), \(b=3+4i\), and
\[
 F:E\times E\longrightarrow E\times E,\qquad F(x,y)=([2a]x,[2b]y).
\]
Let \(\Delta\) be the diagonal. The factor degrees are \(N(10)=100\) and \(N(6+8i)=100\), since the degree of multiplication by a Gaussian integer is the index of its image on the period lattice. Both factors are étale. To see polarization at the level of line bundles, put \(M_0=\mathcal O_E([0])\) and \(M=M_0^{\otimes2}\). For an isogeny \(u\) of degree \(d\), the line bundle \(u^*M_0\otimes M_0^{\otimes(-d)}\) is symmetric and in \(\operatorname{Pic}^0(E)\). Inversion acts as dualization on \(\operatorname{Pic}^0(E)\), so this symmetric bundle has order dividing two. Hence \(u^*M\simeq M^{\otimes d}\). Consequently \(F^*(M\boxtimes M)\simeq (M\boxtimes M)^{\otimes100}\).

The ratio \(b/a=(2+i)/(2-i)\) is not a root of unity; the numerator and denominator are nonassociate Gaussian primes of norm \(5\). The tangent line of \(F^m(\Delta)\) at the origin has slope \((b/a)^m\). The lines are pairwise distinct, so \(\Delta\) is not preperiodic, in particular not periodic.

The construction is algebraic over \(\mathbb Q(i)\): one can use the model \(E:y^2=x^3-x\), with \([i](x,y)=(-x,iy)\), which is the complex elliptic curve of lattice type \(R\). All branch points below are torsion, hence algebraic, and the starting point is \((0,0)\).

## Constructing one coherent branch

The group \(E[2^n]\) is the free rank-one \(R/(2^n)\)-module \(2^{-n}R/R\). We use generators of that module, not just points of exact group order. If \(z/2^n\) represents such a point, \(z\) is a unit modulo \(2^n\) for \(n>0\). Both \(a\) and \(b\) are units modulo all powers of \(2\), because their norms are odd.

For \(n\ge1\), let \(k(n)\) be the multiplicative order of \(b/a\) in \((R/(2^n))^\times\), and set \(k(0)=1\). Suppose the branch is defined up to depth \(n\) with \(b_n=(T,T)\), where \(T=z/2^n\) is a generator (the zero point is the generator at \(n=0\)). Fix \(k=k(n)\). Choose an odd integer \(z'\) satisfying \(a^kz'\equiv z\pmod{2^n}\), using an odd integer numerator \(z\) inductively. If \(n=0\), take \(z'=1\). Let \(T'=z'/2^{n+k}\) in \(E\). Since \(a^k\equiv b^k\pmod{2^n}\),
\[
 [2^ka^k]T'=[2^kb^k]T'=T.
\]
Put \(b_{n+j}=F^{k-j}(T',T')\) for \(0\le j\le k\). This agrees with the already chosen \(b_n\), gives coherence at every intermediate index, and both coordinates at depth \(n+j\) generate \(E[2^{n+j}]\) as \(R/(2^{n+j})\)-modules. Indeed, they have that denominator and numerators obtained from \(z'\) by multiplying with powers of \(a\) or \(b\), still units modulo \(2\). Start at \(b_0=(0,0)\) and repeat indefinitely.

## Exact return times

Suppose \(b_s\in\Delta\) and \(b_{s+g}=(U,U)\in\Delta\) with \(g>0\). Coherence and equality of coordinates at depth \(s\) imply
\[
 [2^g(a^g-b^g)]U=0.
\]
Since \(U\) generates \(E[2^{s+g}]\), this is equivalent to \(a^g-b^g\in 2^sR\). Therefore at any such pair of returns with earlier index \(s>0\), \(k(s)\mid g\). Conversely, given any diagonal point with a generator of \(E[2^s]\), the construction above works for every such \(g>0\), with \(g\) in place of \(k(s)\). This is the exact condition for an admissible gap, not a claim that every branch realizes every admissible gap.

By choosing the least admissible gap at every step, the branch has precisely the diagonal-return indices
\[
 S=\{n_j:j\ge0\},\qquad n_0=0,\qquad n_{j+1}=n_j+k(n_j).
\]
There are no other returns between successive chosen indices, because they would have smaller positive gaps starting from \(n_j\). For each fixed \(g>0\), the nonzero Gaussian integer \(a^g-b^g\) is divisible by only finitely many powers of \(2\), so at most finitely many pairs of returns can have gap \(g\). In particular \(S\) contains no infinite arithmetic progression; since it is infinite, it cannot be a finite union of arithmetic progressions, even with singletons allowed. The diagonal points at the return indices are distinct because their exact orders are \(2^{n_j}\); any infinite subset of the irreducible curve \(\Delta\) is Zariski dense. This proves both negative answers.

For an explicit formula, regard \(\nu_2(w)\) as the largest integer \(k\) with \(w\in 2^k\mathbb Z_2[i]\), for nonzero \(w\in\mathbb Z_2[i]\). Put \(r=b/a\). Then
\[
 r-1=2(-1+2i)/5,\qquad r^2-1=8(-4+3i)/25.
\]
The displayed factors after \(2\) and \(8\) are units. For odd exponents, summing the geometric series preserves the valuation because \(r\equiv1\bmod2\). For powers of two after the first squaring, each subsequent factor \(r^{2^t}+1\) is \(2\) times a unit since \(r^{2^t}\equiv1\bmod8\) for \(t\ge1\). The even exponents then follow by multiplying these powers by an odd exponent. Thus \(\nu_2(r^g-1)=1\) for odd \(g\), and \(2+\nu_2(g)\) for even \(g\). It follows that \(k(0)=k(1)=1\), \(k(2)=2\), and \(k(n)=2^{n-2}\) for \(n\ge3\). In particular \(S\) begins \(0,1,2,4,8,72,72+2^{70},\ldots\). Its gaps tend to infinity, so it has upper Banach density zero, as permitted by Bell–Ghioca–Tucker's Theorem 1.8.

Although \(F,\Delta,b_0\) have a fixed number field of definition and every \(b_n\) is algebraic, the full branch is not defined over a single finitely generated field of characteristic zero. For such a field within \(\mathbb C\), the part algebraic over \(\mathbb Q\) is a number field, and an elliptic curve has finite torsion over a number field. Here the orders grow as \(2^n\). This is not a counterexample to a formulation with all points in a fixed such field.

## Related Work

Bell–Ghioca–Tucker, [2014 v1, Theorem 1.7 and Question 1.8](https://arxiv.org/pdf/1401.6659v1#page=4), and [2015, Theorem 1.8 and Question 1.9](https://doi.org/10.7169/facm/2015.53.2.7), allow a Banach-density-zero residual set and explicitly ask whether the CM counterexamples to the original dynamical Manin–Mumford conjecture can answer the stronger coherent question. Their [2016 monograph, Theorem 14.1.3.4 and discussion](https://personal.math.ubc.ca/~dghioca/papers/book.pdf#page=264), recalls the weak conclusion.

Ghioca–Tucker–Zhang, [*Towards a dynamical Manin–Mumford conjecture*, IMRN 2011, Theorem 1.2](https://doi.org/10.1093/imrn/rnq283), exploit CM endomorphisms to show that dense preperiodic points need not imply subvariety preperiodicity. Xie [2018, Example 1.4](https://msp.org/ant/2018/12-7/ant-v12-n7-p07-s.pdf#page=5), explicitly credits Ghioca's map \(F=([10],[6+8i])\) for the statement about the union of all backward fibers. That example does not specify a coherent branch. The modular compatibility argument above is what turns it into a counterexample to the coherent formulations. Xie proves his conjecture for lifts of Frobenius (Theorem 1.7). Wayne Peng [2023, *Unlikely intersection problems for restricted lifts of a p-th power*, Theorem 1.8](https://doi.org/10.1016/j.jnt.2023.01.015) gives a related result for restricted lifts of a \(p\)-th power on affine space under additional reduction and algebraicity hypotheses.

Xie's [*Around the dynamical Mordell–Lang conjecture*, 2026, Conjecture 9.12 and Example 9.11, preprint arXiv:2307.05885v2](https://arxiv.org/pdf/2307.05885v2#page=27), restates the unrestricted coherent conjecture and repeats the full-backward-fiber example. Compare [Mishra, 2026, arXiv:2609.15121v1, Theorems 1.1–1.3](https://arxiv.org/abs/2609.15121) and [Zhang Yuanming, 2026, arXiv:2609.07419v1](https://arxiv.org/abs/2609.07419): their statements concern forward orbits for coordinate maps or relatively étale systems. [Goel, December 2026, *The Dynamical Mordell–Lang Conjecture Is Decidable for Abelian Varieties…*, source v1.32](https://github.com/david44hello/paper_dynamical-mordell-lang-decidability/tree/v1.32) studies the computation of forward return sets and two-forward-orbit intersections, not one branch of inverse choices. Zhang and Yang's [Hexagon 2612.02288v2](https://hexagonmath.org/2612.02288v2) concerns the Ghioca–Tucker reformulation of dynamical Manin–Mumford with dense preperiodic points and a commuting-map condition (Theorem 1.1); it does not construct a coherent backward branch.


## AI Usage

OpenAI Dot (Astra 6.3, Max reasoning) developed the coherent branch and drafted the note.

## AI Reviewers

A separate OpenAI Dot review checked the original formulations, the Gaussian integer divisibility, and the exact return set.
