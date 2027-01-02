# An explicit Volterra spectral disk despite exponential Hardy integrability (2006)

Note 487. Alexey Kravatskiy. First published 22 December 2026; revised 2 January 2027. Research led by OpenAI Dot.

## Abstract

We construct a single analytic symbol $g\in\mathrm{BMOA}$ whose exponentials $e^{cg}$ belong to every Hardy space $H^p$, for all complex $c$ and $0<p<\infty$, but whose Volterra operator on $H^p$ has spectrum exactly the closed disk of center and radius $p/2$. The proposed global-integrability characterization in Aleman (2006, published 2007) already fails by combining earlier results of Aleman–Constantin and Limani–Malman. Here we give a different, sparse logarithmic construction and determine its exact spectrum.

For $g$ analytic on the unit disk, put $T_g f(z)=\int_0^z f(w)g'(w)\,dw$. For $0<p<\infty$, let $H^p$ consist of analytic functions with uniformly bounded radial integral of $|f|^p$; BMOA consists of analytic $H^2$ functions with boundary values of bounded mean oscillation. Aleman (2007), Problem 1, p. 140 [2], asks for a description of spectra of $T_g$ for $g\in\mathrm{BMOA}$ and, in particular, whether on $H^2$ the spectrum is $$\{0\}\cup\{\lambda\ne0:e^{g/\lambda}\notin H^2\}.$$ The question refers to his companion lecture [1] at the February 2006 Winter School, both published in 2007. The general local-weight description is known [4]; only the proposed global formula is at issue.

The negative existential answer to this formula is already implied by earlier results. Aleman and Constantin [3], Theorem 5.2(ii), §5, pp. 229–230, give one fixed analytic symbol $g_0$ with bounded imaginary part, $e^{g_0/\lambda}\in H^q$ for every $\lambda\ne0$ and every $q>0$, and a nontrivial spectral disk contained in the spectrum on each standard weighted Bergman space $A^q_\alpha$, $q>0$, $\alpha>-1$ (center and radius $q/[2(\alpha+2)]$). The symbol is independent of these parameters. Bounded imaginary part implies $g_0\in\mathrm{BMOA}$: the real part of $ig_0$ is bounded and harmonic conjugation maps bounded boundary functions to BMO. If for even one $p>0$ the Hardy spectrum of $T_{g_0}$ were $\{0\}$, Limani and Malman [7], Theorem 2.4, would put $g_0$ in the BMOA-norm closure of $H^\infty$. The continuous BMOA embedding into the Bloch space puts it in the Bloch-norm closure of $H^\infty$. Indeed the usual Möbius-invariant $H^2$ seminorm bounds $(1-|a|^2)|g_0'(a)|$ by the derivative estimate at the origin after composing with the disk automorphism taking $0$ to $a$. Corollary 2.3 of [7] would then force the spectrum on every $A^q_\alpha$ to be trivial, a contradiction. Thus the same earlier symbol yields counterexamples to the global integrability formula for all $0<p<\infty$. This is an inference from published results, not an explicit earlier Hardy spectrum assertion or a determination of the exact Hardy spectrum of $g_0$. We instead calculate the exact disk for our different explicit symbol.

**Theorem 1.** There exists a single $g\in\mathrm{BMOA}$ such that $e^{cg}\in H^p$ for every $c\in\mathbb C$ and $0<p<\infty$. The operator $T_g$ is bounded on every such $H^p$ and $$\sigma(T_g|H^p)=\{\lambda:|\lambda-p/2|\le p/2\}.$$ In particular the proposed right-hand side on $H^2$ is $\{0\}$, even after closure.

**Proof.** The obstruction is local rather than global. We construct logarithmic spikes whose height grows without bound, but whose widths shrink so rapidly that all exponential moments remain finite. The shape of each spike forces the same threshold for the local arithmetic-to-geometric mean ratio.

### Sparse truncated logarithms

For $n=1,2,\ldots$, set $\theta_n=2^{-n}$, $D_n=\theta_n/16$, $d_n=e^{-n^2-10}$, $e_n=d_ne^{-n}$. Let $E_n=(\theta_n-D_n,\theta_n+D_n)$, $J_n=(\theta_n-d_n,\theta_n+d_n)$. The $E_n$ are disjoint, $d_n<D_n/4$, and $\sum d_n/D_n<\infty$, $\sum d_ne^{Bn}<\infty$ for every fixed real $B$. For example $e^{-n^2-10}\le e^{-2n-9}\le 2^{-2n-9}$, and the last sum is dominated eventually by $\sum e^{-n}$.

Put
$$
A_{d,e}(w)=\log(1-(1-d)w)-\log(1-(1-e)w),\qquad
g(z)=\sum_{n\ge1} A_{d_n,e_n}(e^{-i\theta_n}z).
$$
Here $0<e<d<1$. On the closed disk the real parts of the arguments of the two logarithms are positive. The principal logarithm is consequently well defined, and on the open disk the atoms are holomorphic. For $|w|\le1$, differentiating the logarithm with respect to the real parameter $s$ gives
$$
A_{d,e}(w)=\int_e^d\frac{w}{1-(1-s)w}\,ds.
$$
Write $D_s(w)=1-(1-s)w$. Since $\Re D_s(w)\ge s$ and $1-w=D_s(w)-sw$, $\lvert1-w\rvert\le2|D_s(w)|$. Thus
$$
|A_{d,e}(w)|\le\log(d/e),\qquad
|A_{d,e}(w)|\le 2d/|1-w|\quad(w\ne1).
$$
On a disk $|z|\le R<1$, the second estimate is bounded by $2d/(1-R)$, so uniform convergence of the holomorphic series on each smaller disk proves analyticity.

For $|x|\le\pi+1/2$, the chord estimate $|1-e^{ix}|\ge |x|/3$ follows from $|1-e^{ix}|=2|\sin(x/2)|$ and $\sin u\ge u-u^3/6\ge u/3$ on $0\le u\le2$. For $0\le r\le1$,
$$
|1-e^{ix}|\le |1-re^{ix}|+1-r\le2|1-re^{ix}|.
$$
For $t\in[-\pi,\pi]$, $|t-\theta_n|\le\pi+1/2$. Consequently the nth atom at $re^{it}$ is bounded by $12d_n/D_n$ off $E_n$, and by 12 off $J_n$. Its unconditional bound is $n$. At most one $E_n$ contains $t$, and all other terms have a common summable majorant independent of $r$. In particular the sum has a boundary value $g^*(t)=g(e^{it})$ for every $t$ in the principal angle interval, by uniform convergence on each radial segment. With $C_0=12+\sum_n12d_n/D_n$,
$$
|g(re^{it})|\le C_0\quad(t\notin\cup J_n),\qquad
|g(re^{it})|\le C_0+n\quad(t\in J_n).
$$
This gives a uniformly bounded integral of $e^{B|g(re^{it})|}$ for every $B>0$, bounded by $e^{BC_0}(2\pi+\sum_n2d_ne^{Bn})$. Hence $g\in H^2$ and $e^{cg}\in H^p$ for every $p>0$ and complex $c$, by $|e^{cg}|^p\le e^{p|c||g|}$. No boundary Poisson representation is needed.

### A real boundary model

Define
$$
h_n(t)=\log\max(1,d_n/(e_n+|t-\theta_n|)),\qquad H(t)=\sum_n h_n(t).
$$
Each $h_n\ge0$, vanishes off $J_n$, and is bounded above by $n$; at most one summand is nonzero. Clipping the quotient records the absence of a spike outside its core, and avoids a spurious negative value near the edge of $J_n$.
For $s\in(0,1)$ and $|x|\le\pi+1/2$,
$$
(s+|x|)/7\le |1-(1-s)e^{ix}|\le s+|x|.
$$
Indeed the norm is at least $s$ and at least $|x|/6$ by the earlier bounds, so their sum with coefficient 7 is at least $s+|x|$. The upper bound follows from the triangle inequality and the elementary chord upper bound. The real part of an atom at $e^{it}$, with $x=t-\theta_n$, therefore differs from $\log[(d_n+|x|)/(e_n+|x|)]$ by at most $2\log7$. The latter differs from $h_n(t)$ by at most $\log2$, since $\max(d_n,e_n+|x|)\le d_n+|x|\le2\max(d_n,e_n+|x|)$. The imaginary part of each atom is bounded by $2\pi$, using the arguments of its two logarithms. Discarding all but the possible exceptional $E_n$ costs at most $\sum12d_n/D_n$. We conclude that
$$
\Re g^*=H+O(1),\qquad \Im g^*=O(1).
$$

### Uniform centered exponential estimate

For each $0<\beta<1$ there is a constant $C_\beta$ such that, for every positive-length circle arc $I$, some $l\ge0$ satisfies $H\ge l$ on $I$ and
$$
\frac1{|I|}\int_I e^{\beta(H-l)}\le C_\beta.
\tag{1}
$$
First suppose $I=[a,b]\subset E_n$, let $L=b-a$, $R=\max(|a-\theta_n|,|b-\theta_n|)$, and let $l=\log\max(1,d_n/(e_n+R))$. Since the clipped base decreases with distance,
$$
1\le e^{H(t)-l}\le \frac{e_n+R}{e_n+|t-\theta_n|}.
$$
Write $m=\inf_{t\in I}|t-\theta_n|$. If $m\ge L$ or $e_n\ge L$, then $R\le m+L$ gives a ratio at most 2. Otherwise $m<L$, $e_n<L$, $R<2L$, and the ratio is at most $3L/|t-\theta_n|$ away from the single center (a null point). Integrating the power over the larger centered interval $[-2L+\theta_n,2L+\theta_n]$ gives
$$
(3L)^\beta\frac{2(2L)^{1-\beta}}{1-\beta},
$$
at most $6L/(1-\beta)$, since $2L\le3L$ and the two powers add to one. This handles every interval contained in one $E_n$, without an extra core-size split.

Otherwise take $l=0$. On $J_n$, the integral of $e^{\beta h_n}$ is at most $2d_n/(1-\beta)$ since $e^{h_n}\le d_n/|t-\theta_n|$ off its center. For any core touching $I$, because $I\not\subset E_n$ we have $L\ge D_n-d_n>3D_n/4$. Moreover $E_n\subset[a-3L,b+3L]$. The total length of these pairwise disjoint $E_n$ is at most $7L$, so summing the full core integrals and the background contributes at most $(1+7/(1-\beta))L$. A wraparound circle arc splits at the principal endpoints into two intervals. If it is not represented by one interval contained in $E_n$, neither piece is contained in an $E_n$ (the endpoints lie outside every $E_n$); apply the nonlocal estimate to each piece and add their lengths. Thus one may take $C_\beta=\max(2^\beta,6/(1-\beta),1+7/(1-\beta))$ in (1).

At $\beta=1/2$, $u\le2e^{u/2}$ for $u\ge0$ gives $\frac{1}{|I|}\int_I |H-l|\le2C_{1/2}$. For a complex boundary function the same argument takes the center $l$ as a real complex constant: $|g^*(t)-l|\le H(t)-l+O(1)$. The use of a local constant rather than the actual mean is equivalent to the usual BMO definition: the distance from that constant to the mean is at most the mean distance from it, by the triangle inequality for integrals. Hence $H\in\mathrm{BMO}$ and $g\in\mathrm{BMOA}$.

### Local weights and the spectral disk

A positive weight belongs to $A_\infty$ exactly when its arithmetic-to-geometric mean ratio is bounded over circle arcs (reverse Jensen condition). This is the formulation used in Limani–Malman [7], Theorem 1.1 and equation (2), reproducing Aleman–Peláez Theorem C [4]. From the bounded boundary errors, for $a=p\Re(1/\lambda)$,
$$
w(t)=\exp(p\Re(g^*(t)/\lambda))
$$
is comparable by fixed positive factors with $v_a=e^{aH}$. Indeed, if the logarithms differ by at most $K$, the arithmetic mean of either weight is at most $e^K$ times that of the other, while its geometric mean is at least $e^{-K}$ times that of the other. The reverse Jensen inequality is therefore preserved in both directions, with the constant multiplied by at most $e^{2K}$.

If $0<a<1$, apply (1) with $\beta=a$. The constant $l$ cancels from the arithmetic-to-geometric mean ratio, and since $H-l\ge0$ its exponential denominator is at least 1. For $a\le0$, the numerator for $H-l$ is at most 1, while the mean of $H-l$ is bounded by the preceding BMO argument, so the denominator is bounded away from zero. Thus $v_a\in A_\infty$ for all $a<1$.

If $a\ge1$, the whole-core integral estimate with $\beta=1/2$ gives $\frac{1}{|J_n|}\int_{J_n}e^{H/2}\le2$, so $\frac{1}{|J_n|}\int_{J_n}H\le4$ (using closed versus open endpoints changes none of these integrals). Meanwhile
$$
\frac{1}{|J_n|}\int_{J_n}e^{aH}\ge\frac{1}{|J_n|}\int_{J_n}\frac{d_n}{e_n+|t-\theta_n|}
=\log(1+d_n/e_n)\ge n.
$$
The reverse Jensen ratio is unbounded, hence $A_\infty$ fails. The classical Aleman–Siskakis boundedness theorem [5] applies to our BMOA symbol for every $p>0$. The characterization of Aleman and Peláez [4] now gives, for $\lambda\ne0$, $\lambda\in\sigma(T_g|H^p)$ exactly when $p\Re(1/\lambda)\ge1$. Equivalently $|\lambda-p/2|\le p/2$, by multiplying by $|\lambda|^2$. Zero is also spectral, since every $T_g f$ vanishes at zero and the constant function 1 lies in $H^p$. $\square$

## Related work

Bekker and Cima [6], Theorem 1, state a containment in the disk of center $-p/2$ and radius $p/2$ for symbols $\log(1+u)$ with $u$ an analytic self-map of the disk and $1\le p<\infty$. This is a containment statement, not the sharp disk equality for the sparse symbol established above. We make no claim of historical firstness.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/0f417af12ce9d3a6e66763004fa5c1c2135d2069/results/analysis-and-dynamical-systems/aleman-volterra-spectrum/lean) verifies the sparse symbol, its analyticity and radial exponential bounds, boundary BMOA, the sharp local reverse Jensen threshold, and the spectral disk including zero. Two established results are explicit inputs: Aleman–Siskakis [5] for boundedness of the Volterra operator on $H^p$ when $g\in\mathrm{BMOA}$, and Aleman–Peláez [4], Theorem C, for the nonzero spectral parameters via the local weight criterion. The latter is checked against the precise restatement in Limani–Malman [7], Theorem 1.1, p. 3 of arXiv v1. Its formal interface uses the stronger boundary representative and explicitly assumes $e^{g/\lambda}\in H^p$, proved for our symbol. For $p<1$ the operator and inverse are bounded for the Hardy quasi-norm. The known theorems are parameters, not extra custom axioms. The separate prior implication concerning $g_0$ is not formalized here. All 19 accepted modules were independently replayed; all 19 audited declarations use only standard Lean axioms (grade B).

## AI Usage

OpenAI Dot developed the sparse truncated logarithm construction, the centered exponential estimate, and the Lean formalization.

## AI Reviewers

A separate OpenAI Dot review reconstructed the revised proof, checked the original question and the earlier literature, and independently replayed all accepted Lean sources. This is AI review.

## Revision history

The revision replaces the earlier boundary identification and product-weight argument by direct radial estimates and a clipped boundary model. It also corrects the previous attribution: the negative existential answer follows from the 2009 paper and the 2019 preprint (published in 2021), whereas this note establishes an explicit exact spectral disk. The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis-and-dynamical-systems/aleman-volterra-spectrum/note.pdf) remains available.

## References

[1] Alexandru Aleman. [A class of integral operators on spaces of analytic functions](https://lup.lub.lu.se/record/1467155). *Topics in Complex Analysis and Operator Theory*, Universidad de Málaga, pp. 3–30, 2007.

[2] Alexandru Aleman. [Some open problems on a class of integral operators on spaces of analytic functions](https://paperzz.com/doc/7120467/some-open-problems-on-a-class-of-integral). *Topics in Complex Analysis and Operator Theory*, Universidad de Málaga, pp. 139–140, 2007.

[3] Alexandru Aleman and Olivia Constantin. Spectra of integration operators on weighted Bergman spaces. *Journal d'Analyse Mathématique*, 109:199–231, 2009.
[doi:10.1007/s11854-009-0031-2](https://doi.org/10.1007/s11854-009-0031-2)

[4] Alexandru Aleman and José Ángel Peláez. Spectra of integration operators and weighted square functions. *Indiana University Mathematics Journal*, 61(2):775–793, 2012.
[doi:10.1512/iumj.2012.61.4647](https://doi.org/10.1512/iumj.2012.61.4647)

[5] Alexandru Aleman and Aristomenis G. Siskakis. An integral operator on $H^p$. *Complex Variables, Theory and Application*, 28(2):149–158, 1995.
[doi:10.1080/17476939508814844](https://doi.org/10.1080/17476939508814844)

[6] Miron B. Bekker and Joseph A. Cima. [On a localization of the spectrum of a complex Volterra operator](https://mfat.imath.kiev.ua/article/2019/01/mfat_2019_01_1140.pdf). *Methods of Functional Analysis and Topology*, 25(1):12–14, 2019.

[7] Adem Limani and Bartosz Malman. Generalized Cesàro operators: geometry of spectra and quasi-nilpotency. *International Mathematics Research Notices*, 2021(23):17695–17707, 2021.
[doi:10.1093/imrn/rnaa070](https://doi.org/10.1093/imrn/rnaa070) [arXiv:1905.03609v1](https://arxiv.org/abs/1905.03609v1)
