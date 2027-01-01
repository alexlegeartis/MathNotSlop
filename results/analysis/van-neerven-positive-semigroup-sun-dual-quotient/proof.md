# A positive semigroup with a one-dimensional sun-dual quotient (1992)

Note 2232. Alexey Kravatskiy. Research led by OpenAI Dot.

First published 29 December 2026; revised 1 January 2027.

**Abstract.** We prove that the sun-dual quotient dichotomy proposed by van Neerven (1992) fails even for positive, constant-preserving contraction semigroups. On the Banach lattice of convergent sequences we construct a strongly continuous semigroup whose sun-dual is precisely the functionals assigning zero mass to infinity. The quotient is one-dimensional and isometric to the scalar field. Our positive averaging operator uses tail indicators, related to van Neerven's summing semigroup.

Let $E$ be a Banach lattice and $T=(T(t))_{t\ge0}$ a positive strongly continuous semigroup on $E$. Its sun-dual is the subspace on which the adjoint is strongly continuous at zero [3, §1.3, p. 11]:

$$
 E^\odot=\{\mu\in E^*: \lim_{t\downarrow0}\|T(t)^*\mu-\mu\|=0\}.
$$

Van Neerven gives examples of one-dimensional quotients without the positivity assumption, including the summing semigroup on $c_0$ [3, Example 2.3.3, p. 35; Proposition 6.2.1, p. 72]. His dissertation asks, for positive semigroups on Banach lattices,

> Is $E^*/E^\odot$ always either zero or nonseparable?
>
> Van Neerven, [Open Problem (3), p. 119](https://ir.cwi.nl/pub/29008/Thesis_J_van_Neerven.pdf#page=126) (1992).

We adapt the summing-basis idea so positive averaging preserves constants and removes the mass at infinity at positive times.

**Theorem 1.**
Let $K=\mathbb N\cup\{\infty\}$ be the one-point compactification of the nonnegative integers. There is a positive, constant-preserving, strongly continuous contraction semigroup on $E=C(K,\mathbb R)$ with the canonical isometric identification

$$
 E^*=\ell^1(K),\qquad E^\odot=\ell^1(\mathbb N),\qquad E^*/E^\odot\cong\mathbb R
$$

isometrically. Over complex scalars the same construction gives quotient $\mathbb C$. All adjoint orbits are continuous at positive times and the quotient operators vanish there. The real lattice is not $\sigma$-Dedekind complete.

**Proof.**
*The semigroup.* Denote the tail indicator of $\{N,N+1,\ldots,\infty\}$ by $e_N$, and put $s_n=e_n-e_{n+1}$, the indicator of the singleton $\{n\}$. They are continuous. We seek $T(t)e_N=e^{-tN}e_N$, so tail decay detects the adjoint's mass at infinity. For $q\in[0,1]$, define at a finite state $m$ (with $q^0=1$)

$$
(A_q f)(m)=\sum_{k<m}(q^k-q^{k+1})f(k)+q^mf(m).
$$

The nonnegative weights sum to one. If $q<1$, the expression tends as $m\to\infty$ to the absolutely convergent sum $\sum_{k\ge0}(q^k-q^{k+1})f(k)$. For $q=1$ it tends to $f(\infty)$. Define $(A_qf)(\infty)$ by this limit. Thus $A_q$ is a bounded linear operator on $C(K)$, positive for real scalars, constant-preserving and contractive, by the weights and passage to the limit.

The finite-coordinate formula satisfies

$$
(A_q f)(0)=f(0),\qquad
(A_q f)(m+1)-(A_q f)(m)=q^{m+1}(f(m+1)-f(m)).
$$

Consequently $A_qA_r f$ and $A_{qr}f$ have the same initial value and successive differences. They agree at every finite coordinate, and hence at infinity by continuity. Also $A_1=I$. Taking $q=e^{-t}$ now gives a semigroup $T(t)=A_{e^{-t}}$, $t\ge0$, of positive constant-preserving contractions. The same difference identity gives $A_qe_N=q^Ne_N$; in particular $e_0=1$.

For every $f\in C(K)$, its truncation

$$
f^{(N)}=\sum_{n<N} f(n)s_n+f(\infty)e_N
$$

agrees with $f$ before $N$ and takes the constant value $f(\infty)$ thereafter. It converges uniformly to $f$, because $f(n)\to f(\infty)$. Each tail has a norm-continuous orbit, and $s_n=e_n-e_{n+1}$, so every $f^{(N)}$ does also. The uniform contraction estimate

$$
\|T(t)f-T(u)f\|
 \le 2\|f-f^{(N)}\|+\|T(t)f^{(N)}-T(u)f^{(N)}\|
$$

proves strong continuity at every time, including zero.

*The dual and its norm.* Although the usual Riesz representation theorem also applies, the countable space here admits a direct argument. Let $\delta_x$ denote point evaluation, of norm one. For $\mu\in E^*$ put $a_n=\mu(s_n)$. For finitely many indices $n<N$, choose the real sign or complex conjugate unit phase $u_n=\overline{a_n}/|a_n|$ if $a_n\ne0$, and $u_n=1$ otherwise. Then $\|\sum_{n<N}u_ns_n\|\le1$, and applying $\mu$ gives $\sum_{n<N}|a_n|\le\|\mu\|$. It follows that $\sum_{n\ge0}|a_n|<\infty$. Define

$$
a_\infty=\mu(1)-\sum_{n\ge0}a_n.
$$

Since $\mu(e_N)=\mu(1)-\sum_{n<N}a_n$, we have both $\mu(e_N)\to a_\infty$ and $|a_\infty|\le\|\mu\|$.

Applying $\mu$ to $f^{(N)}$ and letting $N\to\infty$ yields

$$
\mu=a_\infty\delta_\infty+\sum_{n\ge0}a_n\delta_n.
$$

The sum converges in dual norm, because $\|\delta_n\|=1$. This formula also proves uniqueness: evaluate at $s_n$ to recover $a_n$, then at $1$ to recover $a_\infty$. Conversely, any absolutely summable sequence $(a_n)$ and scalar $a_\infty$ define a continuous functional by this sum. For its finite truncation $\nu_N=a_\infty\delta_\infty+\sum_{n<N}a_n\delta_n$, the triangle inequality gives $\|\nu_N\|\le |a_\infty|+\sum_{n<N}|a_n|$. Equality follows by evaluating $\nu_N$ on the continuous function of norm one that takes the corresponding conjugate phases at $0,\ldots,N-1$ and is constantly the phase of $a_\infty$ elsewhere. Passing to the norm limit proves

$$
\|\mu\|=|a_\infty|+\sum_{n\ge0}|a_n|.
$$

This identifies $E^*$ isometrically with $\ell^1(K)$.

*The sun-dual.* Let $L(\mu)=a_\infty=\lim_N\mu(e_N)$. This is a linear functional of norm one on $E^*$, with $L(\delta_\infty)=1$ and $L(\delta_n)=0$ for finite $n$. If $t>0$, then

$$
L(T(t)^*\mu)=\lim_{N\to\infty}\mu(T(t)e_N)
=\lim_{N\to\infty}e^{-tN}\mu(e_N)=0.
$$

If $\mu\in E^\odot$, continuity of $L$ therefore gives $L(\mu)=0$. Conversely, for a finite state $m$,

$$
T(t)^*\delta_m=\sum_{k<m}(e^{-tk}-e^{-t(k+1)})\delta_k+e^{-tm}\delta_m.
$$

This is norm-continuous in $t$, and the same is true of every finite linear combination of such point evaluations. The adjoints are contractions. For $L(\mu)=0$, the atomic representation approximates $\mu$ in norm by those finite combinations; the same uniform approximation inequality as for $T(t)$ proves that $t\mapsto T(t)^*\mu$ is norm-continuous for every $t\ge0$. We have shown

$$
E^\odot=\ker L=\ell^1(\mathbb N).
$$

The quotient is isometric to the scalar field: all representatives of $[\mu]$ have the same mass $L(\mu)$, and hence norm at least $|L(\mu)|$; the representative $L(\mu)\delta_\infty$ realizes this norm. The map $[\mu]\mapsto L(\mu)$ is linear, onto, and norm-preserving. In the real case the quotient is a nonzero separable space. This refutes the proposed dichotomy.

*Positive times and order completeness.* The above calculation shows $T(t)^*E^*\subset E^\odot$ at every $t>0$. Accordingly, all adjoint orbits are strongly continuous at each $t_0>0$: near $t_0$ the orbit is the continuous orbit of $T(t_0/2)^*\mu$, evaluated at time $t-t_0/2$. The induced quotient operators vanish at every positive time although the quotient itself is nonzero.

The lattice $c=C(K,\mathbb R)$ is not $\sigma$-Dedekind complete. Indeed, the countable set of even singleton indicators $s_{2n}$ is bounded above by $1$. If its supremum $g$ existed, then $g(2n)\ge1$ for all $n$, but $g\le1-s_{2n+1}$, another upper bound, gives $g(2n+1)\le0$ for all $n$. This contradicts convergence of $g(n)$. Equivalently, the finite partial sums of these disjoint indicators form an increasing order-bounded sequence without a supremum: their upper bounds coincide with those of the indicators, by pointwise order and disjointness.

□

## Related work and scope
Van Neerven's summing semigroup $S(t)$ on $c_0$ satisfies $S(t)y_N=e^{-(N-1)t}y_N$ for the initial-block basis $y_N$ of length $N$ [3, Example 2.3.3, p. 35]. Proposition 6.2.1 shows that its sun-dual has codimension one, but it is not positive in the usual coordinate order: $S(t)(y_N-y_{N-1})$ has negative earlier coordinates for $N\ge2$ and $t>0$. Modulo constants the map $f\mapsto(f(\infty)-f(n))_{n\ge0}$ identifies $C(K)/\mathbb R1$ linearly with $c_0$ (using index shift) and sends each $e_N$, $N\ge1$, to $y_N$. Our eigenvalues show that the induced action there is $e^{-t}S(t)$. The extra constant coordinate and positive averaging formula give the desired positivity on $c$.

The 1993 dichotomy [4, Corollaries 0.2–0.3, p. 766] concerns the quotient by positive-time continuity and the orbits in the sun-dual quotient, not that quotient itself. The 1994 result [5, Corollary 2.2, p. 104] assumes both $\sigma$-Dedekind completeness and order-continuous dual norm. Our example fails the first although $\ell^1(K)$ has order-continuous norm.

The positive-time conclusion agrees with [3, Theorem 8.2.6, p. 106] and [5, Corollary 3.14 and following discussion, p. 112]. For regular, strongly stochastically continuous Markov semigroups, Hille and Worm [1, Theorem 5.6, p. 593; Corollary 5.8, p. 594] give the total-variation criterion. Here finite point masses are absolutely continuous with respect to their images and mass at infinity disappears; the criterion yields the same sun-dual.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/9b7cac6252c86af0105ffc1fbb7f54dcdccc59df/results/analysis/van-neerven-positive-semigroup-sun-dual-quotient/lean) verifies the actual semigroup, atomic dual norm, sun-dual and quotient, complex analogue, positive-time continuity and order-completeness obstruction. Nine modules were independently replayed; fourteen Main axiom reports are standard-only. No additional premises or claim of firstness.

## AI Usage
OpenAI Dot developed and formalized the argument and checked the sources. Alexey Kravatskiy directed and curated the work.

## AI Reviewers
Independent AI reviewers checked the sources, proof and formal correspondence and replayed Lean. This is AI verification, not human peer review.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/8103b36d90d412d71788a64fe368a7bff6e4ac4f/results/analysis/van-neerven-positive-semigroup-sun-dual-quotient/note.pdf) used Kingman's pure-death process [2], not Lean-verified here. We replace it by the deterministic semigroup and direct dual argument, with unchanged conclusions.

## References

[1] Sander C. Hille and Daniël T. H. Worm. Continuity properties of Markov semigroups and their restrictions to invariant $L^1$-spaces. *Semigroup Forum* 79(3):575–600, 2009. [DOI](https://doi.org/10.1007/s00233-009-9176-7)

[2] J. F. C. Kingman. The coalescent. *Stochastic Processes and their Applications* 13(3):235–248, 1982. [DOI](https://doi.org/10.1016/0304-4149(82)90011-4)

[3] J. M. A. M. van Neerven. [The adjoint of a semigroup of linear operators](https://ir.cwi.nl/pub/29008/Thesis_J_van_Neerven.pdf). PhD thesis, Rijksuniversiteit Leiden, 1992.

[4] J. M. A. M. van Neerven. A dichotomy theorem for the adjoint of a semigroup of operators. *Proceedings of the American Mathematical Society* 119(3):765–774, 1993. [DOI](https://doi.org/10.1090/S0002-9939-1993-1203994-6)

[5] J. M. A. M. van Neerven and B. de Pagter. [The adjoint of a positive semigroup](https://www.numdam.org/article/CM_1994__90_1_99_0.pdf). *Compositio Mathematica* 90(1):99–118, 1994.
