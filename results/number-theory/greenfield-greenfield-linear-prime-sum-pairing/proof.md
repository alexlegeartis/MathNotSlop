# Eventual prime-sum pairing for arithmetic progressions (1998)

Alexey Kravatskiy

## Abstract
Greenfield and Greenfield conjectured that an increasing integer arithmetic progression with slope \(a\), intercept \(b\) and \(\gcd(a,2b)=1\) admits prime-sum pairings of all sufficiently long even prefixes. We prove this by applying the established Green–Tao linear equations in primes theorem to three consecutive even blocks.

## The question
An integer sequence \(f(1),f(2),\ldots\) has the eventual combinatorial Bertrand property if for every sufficiently large \(n\), its first \(2n\) indexed terms can be partitioned into \(n\) pairs, each with prime sum. [Greenfield and Greenfield (1998), Definition 2 and Conjecture 0](https://cs.uwaterloo.ca/journals/JIS/green.html) asked whether the linear function \(f(j)=aj+b\) with \(\gcd(a,2b)=1\) has this property.

The source discusses increasing arithmetic progressions with positive terms. The displayed conjecture does not explicitly impose a sign on \(a\); if negative slopes are allowed, it is false (take \(f(j)=-j\)). We prove the natural increasing interpretation, even if the first terms are negative.

**Theorem.** Let \(a>0\) and \(b\) be fixed integers satisfying \(\gcd(a,2b)=1\). For every sufficiently large \(n\), the terms \(f(1),\ldots,f(2n)\) admit a pairing of prime sums. Moreover, one can obtain the pairing by reflecting indices inside three consecutive blocks of even size.

## Proof
Set \(c=a+2b\). The gcd condition implies that \(a\) is odd and \(\gcd(2a,c)=1\).

The reflection argument of Greenfield and Greenfield (Theorem 1) pairs an even interval by its endpoints, then its second and next-to-last elements, and so on. In a block \(\{2u+1,\ldots,2v\}\), all pairs have index sum \(2(u+v)+1\), hence all corresponding \(f\)-value sums equal \(2a(u+v)+c\).

Consequently it is enough to find integers \(0<x<y<n\) for which all three numbers
\[
L_1=2ax+c,\qquad L_2=2a(x+y)+c,\qquad L_3=2a(y+n)+c
\]
are prime. The reflections inside \(\{1,\ldots,2x\}\), \(\{2x+1,\ldots,2y\}\), and \(\{2y+1,\ldots,2n\}\) then give the pairing.

We use the unconditional complexity-one case of [Green and Tao's theorem on linear equations in primes, Corollary 1.7 and Eq. (1.8)](https://arxiv.org/pdf/math/0606088v2). In its prime-counting form, for three integer affine-linear forms in two variables with pairwise nonparallel linear parts, bounded coefficients and constants \(O(n)\), the count in a convex box \(K_n\) of area of order \(n^2\), where all forms are positive and of order \(n\), is
\[
(1+o(1))\frac{\operatorname{area}(K_n)}{(\log n)^3}\prod_p\beta_p(n)
 + o(n^2/(\log n)^3),
\]
uniformly for fixed bounds on the size of the system. Here \(\beta_p(n)\) is the local prime-density factor.

Take \(K_n=[n/4,n/3]\times[2n/3,3n/4]\), of area \(n^2/144\). The three linear parts are \((2a,0),(2a,2a),(0,2a)\), pairwise nonparallel, so their complexity is at most one. All forms are of order \(n\) and positive on the box for sufficiently large \(n\). The coefficient and scaled constant bounds depend on fixed \(a,b\) only.

For each prime \(p\), the local factor is
\[
\beta_p(n)=(1-1/p)^{-3}p^{-2}\#\{(x,y)\in\mathbb F_p^2:L_1L_2L_3\ne0\}.
\]
If \(p\mid2a\), all three forms are congruent to nonzero \(c\), so the factor is \((1-1/p)^{-3}>0\).

Otherwise \(p\ge3\), and the three zero sets are one vertical, one diagonal and one horizontal line. Their union contains \(3p-3+\delta\) points, where \(\delta=1\) if the three lines meet at one point and \(\delta=0\) otherwise. Thus
\[
\beta_p(n)=(1-1/p)^{-3}(1-3/p+(3-\delta)/p^2)>0,
\]
since \(p^2-3p+2\ge2\). Moreover each such factor is \(1+O(p^{-2})\), uniformly in \(n\). The finitely many small-prime factors have a uniform positive lower bound, and \(\sum_p p^{-2}<\infty\) controls the tail. Hence \(\prod_p\beta_p(n)\) is uniformly bounded away from zero.

The counting theorem therefore supplies a point \((x,y)\in K_n\cap\mathbb Z^2\) with three prime values for every sufficiently large \(n\). Reflection inside the three blocks completes the pairing.

## Related work and scope
The ordinary-integer case is proved in the original paper from Bertrand's postulate. Its proposed extension by induction can leave a short unmatched initial segment, an obstacle explicitly credited by the authors to Andrew Granville; using three blocks avoids that difficulty. The Green–Tao input is entirely prior; complexity one is classical and unconditional. No effective threshold or new theorem on the distribution of primes is claimed.

The separate nonlinear conjecture in the 1998 paper has been refuted by [Ma and Zhang (2026)](https://doi.org/10.5281/zenodo.25664657). Ordinary prime-sum graph Hamiltonicity results address another problem. Neither result is claimed here.

## AI Usage
OpenAI Dot developed the argument and prepared the note.

## AI Reviewers
A separate OpenAI Dot agent independently checked the proof, original source and related literature. No human or Lean verification of this note is claimed.

## References
- Lawrence E. Greenfield and Stephen J. Greenfield. Some Problems of Combinatorial Number Theory Related to Bertrand's Postulate. *Journal of Integer Sequences* 1 (1998), Article 98.1.2. [Source](https://cs.uwaterloo.ca/journals/JIS/green.html).
- Ben Green and Terence Tao. Linear equations in primes. *Annals of Mathematics* 171 (2010), 1753–1850. [DOI](https://doi.org/10.4007/annals.2010.171.1753), [arXiv:math/0606088v2](https://arxiv.org/abs/math/0606088v2).
- Haobo Ma and Wenlin Zhang. Counterexamples to Greenfield and Greenfield's Conjecture 1 on prime-sum pairings. Zenodo, December 26, 2026. [DOI](https://doi.org/10.5281/zenodo.25664657).
- Hong-Bin Chen, Hung-Lin Fu and Jun-Yi Guo. Hamiltonicity in Prime Sum Graphs. *Graphs and Combinatorics* 37 (2021), 209–219. [DOI](https://doi.org/10.1007/s00373-020-02241-1).
- Yue-Feng She. Hamiltonicity in graphs defined by primes and primitive elements. [arXiv:2609.19114](https://arxiv.org/abs/2609.19114), 2026.
