# Local spectra of unilateral weighted shifts (2003)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1460

Alexey Kravatskiy

Research led by OpenAI Dot

First published 25 December 2026; revised 1 January 2027.

## Abstract

For a unilateral weighted shift with bounded strictly positive weights, we prove that Dunford's condition (C), fat local spectra, and equality of the ordinary spectral radius with the upper growth rate of the weight products are equivalent. We also construct a single shift and vector for which both local spectral-disk assertions in Bourhim's 2003 preprint (published in 2004) fail.

Let $H=\ell^2(\mathbb N_0;\mathbb C)$, with its usual orthonormal basis $e_k$. If the weights $w_k$ are strictly positive and bounded above, the shift $Se_k=w_ke_{k+1}$ is bounded. Define
$$
\begin{gathered}
\beta_0=1,\qquad \beta_n=\prod_{k<n}w_k,\qquad
r=r(S)=\lim_n\|S^n\|^{1/n},\\
r_3=\limsup_n\beta_n^{1/n},\qquad r_S(x)=\limsup_n\|S^nx\|^{1/n}.
\end{gathered}
$$
The ordinary radius is given by the spectral radius formula [9, Theorem 2.6(b)]. The positive bounded weights and the source's orthonormal basis identify its shift unitarily with this model, preserving the local equations, spectral radii, and closed local spectral subspaces. The local resolvent set $\rho_S(x)$ consists of the points having an open neighborhood on which a holomorphic $g$ with values in $H$ satisfies $(S-z)g(z)=x$. Write $\sigma_S(x)=\mathbb C\setminus\rho_S(x)$. Fat local spectra means $\sigma_S(x)=\sigma(S)$ for every nonzero $x$; condition (C) means that $\{x:\sigma_S(x)\subset F\}$ is closed for every closed $F\subset\mathbb C$.

Bourhim [2, pp. 50–51] asks two questions about these shifts and conjectures equivalence of fat local spectra, condition (C), and $r=r_3$. All three appear in the accessible March 2003 preprint, pp. 11–12.

> For every nonzero $x$, is the local spectrum the disk $\{|z|\le r_S(x)\}$, and does it contain the disk $\{|z|\le r_3\}$?
> 
> [Bourhim, Questions 1 and 2, p. 50 (2004)](https://www.impan.pl/shop/publication/transaction/download/product/90721?download.pdf=#page=10), also [arXiv v1, p. 11 (2003)](https://arxiv.org/pdf/math/0303070v1#page=11), paraphrased.

The necessary direction of the conjectured equivalence and the convergent-product-root case are already in [2, Theorem 3.8, p. 50 and p. 51]. We prove the reverse direction without assuming convergence of the product roots, and refute both disk assertions.

**Theorem 1.** For every bounded unilateral shift with strictly positive weights, the following properties are equivalent: fat local spectra, Dunford's condition (C), and $r=r_3$.

We use the following known facts, rather than re-prove them. For a unilateral weighted shift, $\sigma(S)=\{|z|\le r\}$ by [2, Corollary 3.3, p. 47]; every local spectrum lies in the ordinary spectrum (the union identity used in that corollary, from [4, Proposition 1.3.2]), and every nonzero vector has $0\in\sigma_S(x)$ by [2, Proposition 3.1, p. 46]. The implication (C) $\Rightarrow r=r_3$ is [2, Theorem 3.8, p. 50]. Bourhim's proof uses the fact that the local spectral subspace for the $r_3$-disk contains the finitely supported vectors by [2, Theorem 3.5(a), Remark 3.6], and their density and (C) force it to be all of $H$. These earlier facts apply directly to the positive bounded weights considered here. The analytic ingredients used below are the usual Cauchy estimates, Taylor expansion, and maximum modulus principle [5, Theorems 3.3.1, 3.3.8 and Corollary 3.3.7], Hadamard's three-circle theorem [1, § I, (1)], and the normal limit theorem for Banach-valued holomorphic functions [3, Theorem 2(f)].

*Proof.* For $x=(x_k)$, set $c_k=x_k/\beta_k$ and $P_n(z)=\sum_{k=0}^n c_k z^k$. We recall Bourhim's coordinate identity [2, (3.3), p. 49], using this notation. The coordinates of any solution of $(S-z)y=x$ satisfy
$$
-z y_0=x_0,\qquad w_n y_n-z y_{n+1}=x_{n+1}.
$$
Since $\beta_{n+1}=w_n\beta_n$, multiplying the recurrence by the appropriate powers and summing yields
$$
\beta_n P_n(z)=-z^{n+1}y_n.\tag{1}
$$
For $z\ne0$, the forced solution is $y_n=-\beta_n z^{-n-1}P_n(z)$. Conversely, these coordinates satisfy the recurrence by subtracting consecutive partial sums; if the vector series defines a holomorphic $H$-valued function, it solves the local equation. The homogeneous recurrence also shows that $S-z$ is injective for every $z$, including zero because all weights are positive. Thus $S$ has the single-valued extension property, as required for the local-spectrum union identity cited above.

We will also use the shifted-power formulas from [2, Remark 3.4, p. 47]:
$$
(S^n x)_{k+n}=\frac{\beta_{k+n}}{\beta_k}x_k,\qquad
\frac{\beta_{k+n}}{\beta_k}\le\|S^n\|.
\tag{2}
$$
The coordinate formula follows by induction. Taking $x=e_k$ gives the inequality. Conversely, if every ratio on the left is at most $C$, squaring and summing yields $\|S^n x\|\le C\|x\|$.

For any nonnegative sequence $a_n$ possessing an exponential majorant, its upper nth-root growth equals
$$
\inf\{t>0:\exists C>0,\ a_n\le Ct^n\text{ for every }n\}.
\tag{3}
$$
To see this, if a bound holds at $s<t$, then $Cs^n\le t^n$ eventually. Conversely an eventual bound $a_n\le t^n$ for $t>0$ extends to all $n$ by increasing its constant over a finite prefix. For $t$ above the limsup of the roots, the eventual bound follows by the definition of limsup; conversely a majorant at $s$ bounds the limsup by every $t>s$. This proves (3). In particular for every $v>r$ there is $C_v>0$ with $\|S^l\|\le C_v v^l$ for all $l\ge0$, and for $0<t<r_3$ there are arbitrarily large $n$ with $\beta_n>t^n$. For the operator-norm sequence submultiplicativity also directly gives convergence of its roots: if $a_k\le t^k$ at a single positive index $k$, remove blocks of length $k$ and bound the finitely many remaining indices, giving an exponential majorant $a_n\le Ct^n$. Thus the infimum in (3) is no larger than every positive-index root; the eventual upper bounds prove their convergence to the infimum. The established ordinary disk formula identifies this radius with the spectral radius. All three sequences defining $r,r_3,r_S(x)$ have exponential majorants by boundedness of $S$, (2), and the operator norm bound.

Fat local spectra implies (C): the relevant local spectral subspace is either $H$ or $\{0\}$ since $\sigma_S(0)=\varnothing$. As recalled above, (C) implies $r=r_3$. It remains to show that $r=r_3$ forces fat local spectra.

If $r=0$, both the inclusion in the ordinary spectrum and the known zero-inclusion give $\sigma_S(x)=\{0\}$ for nonzero $x$. Suppose $r=r_3>0$. Fix $x\ne0$, and suppose $z_0$ with $R=|z_0|<r$ belongs to its local resolvent. Choose $s>0$ small enough that the closed disk $D(z_0,s)$ is inside a neighborhood admitting the local solution $g$, and $R+4s<r$. Here and below $D(a,b)$ denotes the closed disk. Write $a=R+s$, and bound $\|g(z)\|$ on that first disk by a finite constant $M>0$. Choose $a<t_0<r$, and put $c=\frac12\log(t_0/a)>0$.

We propagate the smallness of $P_n$ from $z_0$ to zero along a fixed finite chain of disks. Choose an integer $N>0$ with $R\le Ns$ and set $z_j=(1-j/N)z_0$ for $0\le j\le N$. The centers all have modulus at most $R$, so $D(z_j,4s)\subset D(0,R+4s)$, and consecutive centers are at distance at most $s$, giving $D(z_{j+1},s)\subset D(z_j,2s)$. Choose
$$
\delta=\frac{c}{2\cdot4^N}.
$$
Choose $t,v$ so that $t_0<t<r<v$ and $v/t<e^{\delta/2}$. Such choices exist because $r>0$: take $t>\max(t_0,r e^{-\delta/2})$ and then $v\in(r,t e^{\delta/2})$.

For arbitrarily large $n$ we have $\beta_n>t^n$. On the first disk, (1) gives
$$
|P_n(z)|\le Ma(a/t)^n\le Ma e^{-2cn}\le e^{-cn}
$$
for all sufficiently large such $n$, uniformly on that disk. For $B=R+4s<v$, use (2), (3), and $|x_k|\le\|x\|$ to bound the same polynomial on $D(0,B)$:
$$
|P_n(z)|\le \frac{\|x\|C_v v^n}{\beta_n}
\sum_{k=0}^n (B/v)^k
\le \frac{\|x\|C_v}{1-B/v}(v/t)^n
\le e^{\delta n}.
$$
The final inequality holds uniformly for all sufficiently large peak indices $n$, since the prefactor is fixed and $v/t<e^{\delta/2}$.

Hadamard's three-circle theorem at radii $s,2s,4s$, together with the maximum modulus principle, says that if a holomorphic polynomial is bounded on $D(z_j,s)$ by $e^u$ and on $D(z_j,4s)$ by $e^v$, it is bounded on $D(z_j,2s)$ by $e^{(u+v)/2}$. Thus an induction proves that
$$
\sup_{D(z_j,s)}|P_n|\le \exp(-cn/4^j).
$$
Indeed $j=0$ was proved above. The outer disk has the global bound, and for $j<N$ we have $\delta\le c/(2\cdot4^j)$, giving $( -c/4^j+\delta)/2\le-c/4^{j+1}$. The next disk is contained in the intermediate disk. At the final disk centered at zero, Cauchy's estimate for any fixed $k\le n$ yields
$$
|c_k|\le s^{-k}\exp(-cn/4^N).
$$
The right side tends to zero as the unbounded peak indices tend to infinity. Hence $c_k=0$ for every $k$, contradicting $x\ne0$.

This proves that the open $r$-disk is contained in the local spectrum. The local spectrum is closed by the definition of the open local resolvent, so its closure is also contained. The reverse inclusion in the ordinary disk is known. This completes the proof. □

**Theorem 2.** There is such a shift $S$ with $r_3=1$, $r=e^8$, and a vector $x\ne0$ for which $1/2\in\rho_S(x)$ but $r_S(x)\ge1$. In particular both Questions 1 and 2 have negative answers.

*Proof.* We construct a vector whose forced coordinates in (1) form a holomorphic solution on a disk near $1/2$, although the products $\beta_n$ reach one at arbitrarily large indices. To reconcile these two requirements, each stage alternates between a correction block, where $\beta_n$ is extremely small while polynomial coefficients are changed, and a recovery block, where the resulting polynomial is already uniformly small and the products rise back to one.

Let $U=\{|z-1/2|<2^{-20}\}$, and let $K=\overline U$. On $K$, $1/4\le|z|\le3/4$. Start at $m=0$ with $P_0=1$, $\beta_0=1$. At a general stage the coefficients up to $m$ and a polynomial $P_m$ of degree at most $m$ have been fixed. Consider the holomorphic function
$$
h(z)=-P_m(z)/z^{m+1}
=\sum_{l\ge0}a_l(z-1/2)^l.
$$
It is holomorphic on the disk of radius $3/8$ centered at $1/2$. Choose $A\ge0$ bounding its modulus on the concentric circle of radius $1/4$ and $B\ge0$ bounding $|P_m|$ on the unit circle. Taylor's theorem and Cauchy's estimate [5] imply $|a_l|\le A4^l$, with convergence to $h$ inside the smaller circle. For an integer $k$, set
$$
D=m+1+k,\quad T_k(z)=\sum_{l=0}^k a_l(z-1/2)^l,
\quad Q(z)=P_m(z)+z^{m+1}T_k(z).
$$
The correction preserves coefficients through index $m$ and has degree at most $D$. We choose $k$ so large that
$$
D\ge4(m+1),\qquad
B+A\sum_{l=0}^k6^l\le e^{3D},\qquad
\frac{Aq^{k+1}}{1-q}\le e^{-8D},\quad q=2^{-18}.
\tag{4}
$$
For example, take $k\ge3(m+1)$ with $e^k\ge 2A+B$. The sum of $6^l$ is at most $6^{k+1}$, $6<e^2$, and $q<e^{-12}$; these give the last two estimates (using $A/(1-q)\le2A\le e^k$). Increasing $k$ if necessary is harmless. On the unit circle $|z-1/2|\le3/2$, so $|T_k(z)|\le A\sum_{l\le k}6^l$. Cauchy's estimate for the polynomial $Q$ bounds all its coefficients by $e^{3D}$. On $K$ the Taylor remainder is bounded by the geometric series $Aq^{k+1}/(1-q)$, since $4|z-1/2|\le q$. Because $Q(z)=z^{m+1}(T_k(z)-h(z))$ and $|z|\le1$, (4) gives
$$
\max_i |[z^i]Q|\le e^{3D},\qquad
\sup_{z\in K}|Q(z)|\le e^{-8D}.
\tag{5}
$$

For $m<n\le D$, take $c_n=[z^n]Q$ and $\beta_n=e^{-8D}$. For $D<n\le2D$, take $c_n=0$ and $\beta_n=e^{-8(2D-n)}$. Then $P_D=Q$, $P_n=Q$ throughout the recovery block, and $\beta_{2D}=1$. Replace $m$ by $2D$ and $P_m$ by $Q$. Because each new peak is strictly larger than its predecessor, the stages exhaust the natural numbers. The prefix-preservation property ensures that every partial polynomial at a recovery stage is exactly the newly constructed $Q$.

Define $w_n=\beta_{n+1}/\beta_n>0$. Every such ratio is at most $e^8$: it drops at the start of correction, equals one inside correction, and equals $e^8$ at each recovery step from $D$ through $2D$. The associated products are exactly the constructed $\beta_n$ by telescoping. There are arbitrarily long recovery blocks, so for every $j$, (2) at the start of a recovery block of length at least $j$ gives $\|S^j\|\ge e^{8j}$; bounded weights give the opposite bound. Thus $r=e^8$. The facts $0<\beta_n\le1$ and $\beta_n=1$ at each peak give $r_3=1$.

Set $x_n=\beta_n c_n$. The correction indices satisfy $|x_n|\le e^{-5D}\le e^{-5n}$ by (5); recovery indices vanish. The same bound holds at index zero, where $x_0=1$. Therefore the vector series $x=\sum_n x_ne_n$ is absolutely convergent in $H$, and $x\ne0$.

For $z\in K$, put $g_n(z)=-\beta_n z^{-n-1}P_n(z)$. In correction, the coefficient estimate gives
$$
 |P_n(z)|\le e^{3D}\sum_{i=0}^n(3/4)^i\le4e^{3D}.
$$

In recovery, $|P_n(z)|\le e^{-8D}$. These imply in either case that $\beta_n|P_n(z)|\le 4e^{-4n}$: use $D\ge n$ in correction and $2D\ge n$ in recovery. Since $|z|\ge1/4$ and $4<e^2$,
$$
|g_n(z)|\le 4e^{-4n}4^{n+1}\le16e^{-2n}.
$$
At index zero the bound holds as well, since $g_0(z)=-1/z$. Each $g_n(z)e_n$ is holomorphic on $U$, and the uniform geometric majorant is summable. Hence $g(z)=\sum_n g_n(z)e_n$ is an $H$-valued holomorphic function on $U$: its partial sums are uniformly bounded and converge in norm, so [3, Theorem 2(f)] applies. Continuous coordinate evaluations give the prescribed coefficients, and the coordinate recurrence verifies $(S-z)g(z)=x$. Consequently $1/2\in\rho_S(x)$.

Finally, as in the lower bound of [2, Remark 3.4, p. 47], (2) with $k=0$ yields $\|(S^nx)\|\ge\beta_n|x_0|=\beta_n$, hence $r_S(x)\ge r_3=1$. Thus the point $1/2$ belongs to both questioned disks but not to the local spectrum. This completes the proof. □

## Related work and scope

Bourhim's Theorem 3.5 distinguishes the local coefficient-series convergence radius from $r_3$. His accessible March 2003 preprint notes that part of its material appeared in his 2001 thesis and that a first version circulated in 2002; we have not independently recovered those earlier texts. The added-in-proof paragraph in [2, p. 68] records the overlap with Miller, Miller and Neumann.

Miller, Miller and Neumann [7, p. 73] attribute a related conjecture to a 2001 preprint of Bourhim and Zerouali, *Which weighted shift operators have Dunford's condition (C)?* (their reference 4, p. 87): a weighted shift with (C) should have fat local spectra or a circle spectrum. We have not recovered that preprint. Their Corollary 2.3 (p. 80) establishes constancy of the inner and outer local spectral radii under (C), in particular $r_S(x)=r(S)$ for $x\ne0$; taking $x=e_0$ gives the known necessary implication (C) $\Rightarrow r=r_3$. Their Theorem 2.7(i) (p. 83) gives fat local spectra under the stronger Bishop property $(\beta)$. Neither supplies the general reverse implication of Theorem 1. The earlier Proposition (1) of Miller and Miller [6, p. 428] already gives fat local spectra when the lower product-root growth $\liminf_n\beta_n^{1/n}$ equals $r$; they attribute that assertion to their work with Smith [8, Proposition 1], whose full text we have not independently recovered. Their Corollary (p. 429) gives a unilateral weighted shift with (C) but not $(\beta)$. The condition with the lower growth rate does not settle the present upper-growth-rate criterion. We address only the scalar unilateral questions, not the bilateral or operator-weighted cases or the other Bishop-property questions.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/15a9af472f90e9693391b8e846d29a6621d7402a/results/analysis-and-dynamical-systems/bourhim-unilateral-weighted-shift-local-spectra/lean) verifies the actual unilateral shift on complex $\ell^2$, the coordinate and growth identities, the full equivalence including equality with the ordinary spectral radius, and the explicit recursive counterexample with $r_3=1$, $r=e^8$, $r_S(x)\ge1$ and $1/2$ in the local resolvent. Seven established inputs remain explicit theorem premises: the ordinary spectral disk, origin inclusion and ordinary-spectrum inclusion for local spectra, the known necessary implication of condition (C), Taylor expansion with Cauchy bounds, Cauchy's estimate for polynomial coefficients, the three-circle inequality, and the Banach-valued normal limit theorem. Their exact hypotheses and references are stated where used.

Generic analytic ingredients already have Lean developments in Mathlib, including [Taylor expansion](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/TaylorSeries.lean#L45), [Cauchy's estimate](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/Liouville.lean#L44), [the normal limit theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/LocallyUniformLimit.lean#L171), and [the related three-line theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/Hadamard.lean#L608); [the spectral radius formula](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Algebra/GelfandFormula.lean#L133) is also formalized. These generic results are not a formalization of Bourhim's questions, and their specialization to discharge the stated inputs was not separately replayed.

All 20 modules were independently replayed successfully; the 12 main axiom reports use only standard Lean axioms, with the seven established inputs remaining explicit premises. The finite disk-chain proof and recursive correction argument above are the ones formalized.

## AI Usage

OpenAI Dot developed the finite disk-chain propagation proof and recursive Taylor correction construction, checked the historical scope and prepared the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source questions, both proofs, related literature and formal correspondence, and independently replayed Lean. This is AI verification, not human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis-and-dynamical-systems/bourhim-unilateral-weighted-shift-local-spectra/note.pdf) used harmonic measure for propagation and summability estimates over the stages of the counterexample. We replace those steps by a finite disk chain and direct geometric coordinate bounds, matching the Lean formalization. The conclusions are unchanged; source antecedents and the inputs used for verification are now made explicit.


## References

[1] Harold P. Boas. [Three-circles theorem](https://haroldpboas.gitlab.io/courses/618-2004a/apr23.pdf), 2004.

[2] Abdellatif Bourhim. On the local spectral properties of weighted shift operators. *Studia Mathematica*, 163(1):41–69, 2004. [doi:10.4064/sm163-1-3](https://doi.org/10.4064/sm163-1-3) [arXiv:math/0303070v1](https://arxiv.org/abs/math/0303070v1)

[3] Joel Feldman. [Analytic Banach space valued functions](https://personal.math.ubc.ca/~feldman/m511/analytic.pdf), 2018.

[4] K. B. Laursen and M. M. Neumann. *An Introduction to Local Spectral Theory*. London Mathematical Society Monographs, New Series 20. Clarendon Press, 2000. [doi:10.1093/oso/9780198523819.001.0001](https://doi.org/10.1093/oso/9780198523819.001.0001)

[5] Jiří Lebl. [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf). Version 1.10, 2026.

[6] T. L. Miller and V. G. Miller. An operator satisfying Dunford's condition (C) but without Bishop's property ($\beta$). *Glasgow Mathematical Journal*, 40(3):427–430, 1998. [doi:10.1017/S0017089500032754](https://doi.org/10.1017/S0017089500032754)

[7] T. L. Miller, V. G. Miller, and M. M. Neumann. [Local spectral properties of weighted shifts](https://jot.theta.ro/jot/archive/2004-051-001/2004-051-001-005.pdf). *Journal of Operator Theory*, 51(1):71–88, 2004.

[8] T. L. Miller, V. G. Miller, and R. C. Smith. Bishop's property ($\beta$) and the Cesàro operator. *Journal of the London Mathematical Society*, 58(1):197–207, 1998. [doi:10.1112/S0024610798006279](https://doi.org/10.1112/S0024610798006279)

[9] Dana P. Williams. [Lecture Notes on the Spectral Theorem](https://www.math.dartmouth.edu/~dana/bookspapers/ln-spec-thm.pdf), 2018.
