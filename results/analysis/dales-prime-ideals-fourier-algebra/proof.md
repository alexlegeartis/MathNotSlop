# Prime ideals of the Fourier algebra need not be absolutely convex (1989)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1725

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 26 December 2026; revised 1 January 2027

## Abstract

We prove that an algebraic prime ideal of the Fourier algebra $A(\mathbb Z)$ need not be absolutely convex, answering Dales’s 1989 question. The ideal can be dense, with strictly positive witnesses $b\le a\le(1+\eta)b$ for any $\eta>0$. The construction works on every countably infinite discrete abelian group and gives a characterization for all discrete abelian groups. Wang’s December 2026 preprint also establishes the discrete-group conclusions; we retain the disjoint-window proof.

Dales [2, Problem 2, p. 354] asks about the algebra $A(\mathbb Z)$ of Fourier coefficient sequences of functions in $L^1(\mathbb T)$, with pointwise product and the $L^1$ norm. An ideal $P$ of this algebra is absolutely convex if $a\in P$, $b\in A(\mathbb Z)$, and $|b(n)|\le |a(n)|$ for every $n\in\mathbb Z$ imply $b\in P$.

> Is every prime ideal of $A(\mathbb Z)$ absolutely convex?
> *[Dales, Open Problems, Problem 2, p. 354 (1989)](https://maths.anu.edu.au/files/CMAProcVol21-OpenProblems.pdf#page=3), paraphrased.*

Primality here is algebraic, not topological: a proper ideal containing a product contains a factor. Dales contrasts $A(\mathbb Z)$ with $c_0(\mathbb Z)$, where primes are absolutely convex; his companion article [1, §4.1, pp. 73–74] discusses primes in continuous-function algebras. We turn the Wiener–Pitt obstruction into an obstruction to absolute convexity.

**Theorem 1.**
For every countably infinite discrete abelian group $\Gamma$ and every $\eta>0$, there exist $a,b\in A(\Gamma)$ with strictly positive real coordinates such that
$$
0<b\le a\le(1+\eta)b
$$
pointwise, and an algebraic prime ideal $P\subsetneq A(\Gamma)$ such that $a\in P$, $b\notin P$. The ideal $P$ can be chosen dense for the Fourier algebra norm. For an arbitrary discrete abelian group $\Gamma$, every algebraic prime ideal of $A(\Gamma)$ is absolutely convex if and only if $\Gamma$ is finite.

**Proof.**
*Fourier representation.*
Let $K=\widehat\Gamma$ be the compact group of characters on $\Gamma$, with probability Haar measure. For a finite complex regular Borel measure $\mu$ on $K$, set
$$
\widehat\mu(\gamma)=\int_K\psi(-\gamma)\,d\mu(\psi).
$$
Write $B=B(\Gamma)=\widehat{M(K)}$, where $M(K)$ is the unital convolution algebra of these measures with the total variation norm. The transform is injective and isometric onto $B$, convolution becomes pointwise multiplication, and $A=A(\Gamma)=\widehat{L^1(K)}$ is a closed ideal of $B$, with its $L^1$ norm. These are the classical abelian Fourier identifications [3, example following (2.5), (3.4), (3.6), especially $2^\circ$]. We identify $M(K)$ with $C(K,\mathbb C)^*$ by the Riesz representation theorem [6, Theorem 6.19]. In the case $\Gamma=\mathbb Z$, evaluation of a character at $1$ identifies $K$ with $\mathbb T$, with inverse $z\mapsto(n\mapsto z^n)$. This topological group isomorphism preserves normalized Haar measure, by uniqueness, and its coefficient kernel becomes $z^{-n}$, giving the literal algebra of Dales’s question.

Write $\chi_\gamma(\psi)=\psi(-\gamma)$. Multiplying a measure or its integrable density by $\chi_{-c}$ translates its coefficient function by $c$, preserving its respective total variation or $L^1$ norm. The density $\chi_{-c}$ has singleton coefficient function at $c$, by Haar character orthogonality, and has norm one. The involution consisting of conjugation and inversion of the measure gives coordinatewise complex conjugation. Finitely supported coefficient functions are dense in $A$, by the compact-support characterization in [3, (3.4)], since $\Gamma$ is discrete. If $\Gamma$ is infinite, then $K$ is nondiscrete: if it were discrete it would be finite by compactness, making $C(K,\mathbb C)^*$ finite dimensional. But the singleton coefficient functions in $A$ are linearly independent.

*An almost constant coefficient function without an inverse.*
Suppose $\Gamma$ is infinite. The Wiener–Pitt theorem [4, p. 312] on the nondiscrete compact group $K$ supplies a noninvertible $\mu\in M(K)$ and $c>0$ such that
$$
c\le|\widehat\mu(\gamma)|\le C=\|\mu\|.
$$
Set $\sigma=\mu*\mu^*$, where the star is the involution just described. It is noninvertible because $M(K)$ is commutative, and $\widehat\sigma(\gamma)\in[c^2,C^2]$. Set $\rho=1-c^2/C^2\in[0,1)$. Choose a positive integer $L$ with $\rho^L<\eta/(1+\eta)$. In the unital measure algebra set
$$
\nu=\frac{1-(1-\sigma/C^2)^L}{1-\rho^L}.
$$
It is noninvertible: the numerator is a multiple of $\sigma$ by the geometric-sum identity. Its coefficient function $u=\widehat\nu$ is real and lies in $[1,1+\eta]$ everywhere, because $1-\widehat\sigma/C^2\in[0,\rho]$. Since the transform is injective, $1/u$ cannot be the coefficient function of a measure, for otherwise the two measures would have product equal to the identity.

*Detecting noninvertibility in finite windows.*
Now take $\Gamma$ countably infinite. Let $F_N$ be a Følner sequence of finite nonempty subsets of $\Gamma$ and define
$$
w_N(\gamma)=\frac{|\{x\in F_N:x+\gamma\in F_N\}|}{|F_N|}.
$$
The existence follows from amenability of abelian groups and the Følner characterization [5, Definition 1.6.1, Theorem 1.6.5 (3), Example 1.6.6]: enumerate $\Gamma$ and choose $F_N$ to make the normalized symmetric differences for the first $N$ elements at most $1/(N+1)$. The overlap fraction is one minus half the normalized symmetric difference with the translate, hence $w_N(\gamma)\to1$ for every $\gamma$. Each $w_N$ has finite support, is nonnegative, and lies in $A$. It is a coefficient of the regular representation associated with $\mathbf 1_{F_N}/\sqrt{|F_N|}$; the positive-definite coefficient norm identity [3, (1.19)–(1.20), (2.5)] gives $\|w_N\|_B=w_N(0)=1$. On $\mathbb Z$, one may take $F_N=\{0,\ldots,N-1\}$, the familiar Fejér windows.

For each fixed positive integer $m$, set $v_{N,m}=w_N^m/u$. These functions have finite support, hence belong to $A$. We claim
$$
\|v_{N,m}\|_B\longrightarrow\infty .
\tag{1}
$$
Indeed, for $R\ge0$, the ball of coefficient functions of measures of norm at most $R$ is closed for pointwise convergence. Represent measures as continuous linear functionals on $C(K,\mathbb C)$. The product of compact complex discs of radii $R\|f\|_\infty$, indexed by $f\in C(K,\mathbb C)$, is compact; linearity is a system of closed equations, and boundedness gives the continuous linear functionals of norm at most $R$. Evaluating them at each character therefore has compact, hence closed, image in the Hausdorff coefficient product space. If the asserted norms did not tend to infinity, some such ball would contain a subsequence of $v_{N,m}$. But these converge pointwise to $1/u$; closedness would place $1/u$ in $B$, a contradiction.

*Constructing the pair.*
Index blocks by $j=0,1,\ldots$ and let $\varepsilon_j=2^{-(j+1)}$. Choose $N_j$ so large that simultaneously for all $0\le k\le j$
$$
\varepsilon_j^k\|v_{N_j,k+1}\|_B>j+1.
\tag{2}
$$
This is possible by (1) for finitely many $k$’s. Put $S_j=\operatorname{supp}w_{N_j}$. Choose $c_j\in\Gamma$ so that the translates $c_j+S_j$ are pairwise disjoint; at each stage the earlier translates exclude only finitely many shifts, and $\Gamma$ is infinite. Write
$$
W_j(\gamma)=w_{N_j}(\gamma-c_j),\qquad U_j(\gamma)=u(\gamma-c_j).
$$
The translation isometry and the submultiplicative norm give $\|W_j\|_B=1$ and $\|W_jU_j\|_B\le\|u\|_B$. Thus the sums
$$
b_0=\sum_{j\ge0}\varepsilon_jW_j,\qquad
a_0=\sum_{j\ge0}\varepsilon_jW_jU_j
$$
converge in the closed ideal $A\subset B$. Choose an injective natural-number label $i(\gamma)$ for $\gamma\in\Gamma$. Set
$$
r(\gamma)=
\begin{cases}
0,&\gamma\in\bigcup_j(c_j+S_j),\\
2^{-(i(\gamma)+1)},&\text{otherwise}.
\end{cases}
$$
This is a norm-summable linear combination of singleton coefficients, hence in $A$. Put $a=a_0+r,\ b=b_0+r$. Norm convergence implies coefficientwise convergence by the uniform coordinate norm bound. On $c_j+S_j$, $b=\varepsilon_j W_j>0$, $a=\varepsilon_j W_jU_j$; off the union, both equal $r>0$. Since $1\le U_j\le1+\eta$, the strict positivity and pointwise comparison follow.

*Separating by a prime ideal.*
No positive power of $b$ belongs to $aB$. In fact if $b^{k+1}=ah$ with $h\in B$, choose $j\ge k$ with $j+1>\|h\|_B$. The exact block formulas imply the coefficient identity
$$
W_jh=\varepsilon_j^k\operatorname{shift}_{c_j}(v_{N_j,k+1}),
$$
where $\operatorname{shift}_c f(\gamma)=f(\gamma-c)$.
On the block we cancel $\varepsilon_j W_jU_j$ in the equation (all three factors nonzero) and then multiply by $W_j$; off the block both sides vanish. Therefore
$$
\|h\|_B\ge\|W_jh\|_B
=\varepsilon_j^k\|v_{N_j,k+1}\|_B>j+1
$$
by (2), a contradiction. Also $1\notin aB$, for otherwise multiplication by $b$ would yield $b\in aB$. Hence $aB$ is disjoint from the multiplicative set $\{1,b,b^2,\ldots\}$. Algebraic prime-ideal separation gives a prime ideal $Q$ of $B$ containing $aB$ and disjoint from that set: take an ideal maximal among those containing $aB$ and avoiding the set, using Zorn's lemma. It is prime because if $xy\in Q$ with $x,y\notin Q$, both enlarged ideals $Q+(x)$ and $Q+(y)$ meet the set, and multiplication of these two elements puts a member of the set in $Q$. Its intersection $P=Q\cap A$ is an algebraic ideal of $A$, with the prime product condition inherited from $Q$, and is proper because it omits $b$. We have $a\in P$, $b\notin P$, $0<b\le a$, proving the claim about absolute convexity.

Moreover $P$ is dense in $A$: since $a$ has no zero coordinate, every finitely supported coefficient function $f$ equals $a(f/a)$, with $f/a$ again finitely supported. Thus $P$ contains all these functions, and they are dense in $A$.

*All discrete abelian groups.*
If $\Gamma$ is finite, every function on $\Gamma$ is a finite linear combination of singleton coefficients. Suppose $f\in P$ for any algebraic ideal $P$, $g\in A$, and $|g|\le|f|$. Define $h=g/f$ at points where $f\ne0$ and $h=0$ elsewhere. Then $h\in A$, $g=fh\in P$, proving that every ideal is absolutely convex.

If $\Gamma$ is arbitrary infinite, it has a countably infinite subgroup $H$, generated by a countable sequence of distinct elements. By [3, (3.21)], zero extension carries $A(H)$ into $A(\Gamma)$, and restriction carries $A(\Gamma)$ into $A(H)$, since every subgroup of a discrete group is open. Restriction also carries $B(\Gamma)$ into $B(H)$, by restricting a unitary coefficient representation to the subgroup. Apply the countable construction in $H$ and extend $a,b$ by zero. Every identity $b^{k+1}=ah$ in $B(\Gamma)$ would restrict to the prohibited identity in $B(H)$. The same prime separation therefore gives a proper prime ideal of $A(\Gamma)$ containing $a$ but not $b$, while $0\le b\le a$. Strict positivity at every coordinate and density for uncountable $\Gamma$ are not asserted by this construction. This proves the equivalence.

□

## Related work and scope
The recorded 26 December 2026 version of this note and Wang’s recorded 30 December version and Zenodo deposit [7, Theorem 1 and §§2–3] both give the discrete-group conclusions above. Both use polynomial compression of the Wiener–Pitt obstruction and all-power ideal separation. Wang uses nested plateaux and polynomial tests on complementary supports; we use disjoint Følner windows and divergent quotient norms. Wang also claims a dense prime for every infinite discrete abelian group and a classification of all locally compact abelian groups; those extensions are not verified here. The recorded dates do not establish priority of public appearance.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/c90bc957f43c510b95117b74bcf4337722ddab97/results/analysis/dales-prime-ideals-fourier-algebra/lean) verifies the theorem in full, including the actual circle algebra and density in the $L^1$ metric. It uses four explicit classical theorem inputs: the isometric abelian Fourier representation, including the $C(K)^*$ identification and coefficient norms [3, 6]; the Wiener–Pitt theorem [4]; countable Følner overlap [5]; and subgroup extension and restriction [3, (3.21)]. The Haar transfer, compactness of coefficient balls, polynomial compression, disjoint blocks, nondivisibility and prime separation are checked. All 21 modules were independently replayed, with 18 standard-axiom reports. The classical inputs remain explicit premises. Tau Ceti's earlier Lean development proves [abelian amenability](https://github.com/TauCetiProject/TauCeti/blob/08542450a737545b5b1c98ec3f8494a51734e28e/TauCeti/GroupTheory/Amenable/Abelian.lean#L81) and the [countable Følner sequence criterion](https://github.com/TauCetiProject/TauCeti/blob/08542450a737545b5b1c98ec3f8494a51734e28e/TauCeti/GroupTheory/Amenable/DiscreteFoelner.lean#L449) in symmetric-difference form. These components are not imported here.

## AI Usage
OpenAI Dot developed the disjoint-window argument, its extension and Lean formalization, and checked the sources. Alexey Kravatskiy directed and curated the work.

## AI Reviewers
Separate AI reviewers checked the mathematics, sources and formal correspondence and replayed Lean. This is not human peer review.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/6f1c46bef259c9699281446c8cb75b8b259691d3/results/analysis/dales-prime-ideals-fourier-algebra/note.pdf) used the unitization of $A$ and Fejér windows. The revision uses unital $B$, countable Følner windows, a positive complement and explicit Fourier and Haar identifications to match Lean. Conclusions are unchanged and Wang’s overlapping work is credited.

## References

[1] H. G. Dales. [On norms on algebras](https://maths.anu.edu.au/files/CMAProcVol21-Dales.pdf). In Richard J. Loy, editor, *Conference on Automatic Continuity and Banach Algebras*, volume 21 of *Proceedings of the Centre for Mathematical Analysis, Australian National University*, pages 61–96, 1989.

[2] H. G. Dales. [Problem 2 in Open Problems](https://maths.anu.edu.au/files/CMAProcVol21-OpenProblems.pdf#page=3). In Richard J. Loy, editor, *Conference on Automatic Continuity and Banach Algebras*, volume 21 of *Proceedings of the Centre for Mathematical Analysis, Australian National University*, pages 352–362, 1989.

[3] Pierre Eymard. L’algèbre de Fourier d’un groupe localement compact. *Bulletin de la Société Mathématique de France*, 92:181–236, 1964.  
[doi:10.24033/bsmf.1607](https://doi.org/10.24033/bsmf.1607)

[4] Colin C. Graham. A Riesz product proof of the Wiener–Pitt theorem. *Proceedings of the American Mathematical Society*, 44(2):312–314, 1974.  
[doi:10.1090/S0002-9939-1974-0340972-1](https://doi.org/10.1090/S0002-9939-1974-0340972-1)

[5] Jesse Peterson. [Lecture notes on ergodic theory](https://math.vanderbilt.edu/peters10/teaching/Spring2011/ErgodicTheoryNotes.pdf), 2011.

[6] Walter Rudin. *Real and Complex Analysis*. McGraw–Hill, 3rd edition, 1987.

[7] Zhen Wang. Non-absolutely-convex prime ideals in Fourier algebras of locally compact abelian groups. Research preprint J0453, 2026.  
[doi:10.5281/zenodo.25795143](https://doi.org/10.5281/zenodo.25795143)
