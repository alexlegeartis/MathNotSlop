# Non-conjugate Hardy–Hilbert constants (2009)

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1011

Alexey Kravatskiy

Research led by OpenAI Dot

First published 23 December 2026; revised 31 December 2026.

## Abstract

We reconstruct the negative answer to Perić and Vuković's 2009 question on non-conjugate Hardy–Hilbert constants, which already follows from Peachey's 2015 theorem. A logarithmic change of variables turns their inequality into Young's convolution inequality. The sharp Young factor is strictly smaller than one and optimal uniformly over admissible homogeneous kernels. Combining its equality criterion with Kalachev and Sadov's theorem on convolution maximizers identifies exactly the fixed kernels attaining this factor. In particular, the improved universal bound is still strict for the sum kernel \(K(x,y)=(x+y)^{-s}\).

## The question

Let \(p,q>1\) satisfy \(1/p+1/q>1\). Primes on exponents denote Hölder conjugates. Put 

\[
\lambda=1/p'+1/q'=2-1/p-1/q,\qquad r=1/\lambda.
\]

Thus \(0<\lambda<1\) and \(1<p,q,r<\infty\). Let \(s>0\) and let \(K\ge0\) be a measurable kernel on the positive quadrant, homogeneous of degree \(-s\), not equal to zero almost everywhere. Assume that its moments 

\[
k(\alpha)=\int_0^\infty K(1,z)z^{-\alpha}\,dz
\]

 exist and are finite for \(1-s<\alpha<1\). Choose 

\[
A_1\in\big((1-s)/p',1/p'\big),\quad
A_2\in\big((1-s)/q',1/q'\big),\qquad
 p'A_1+q'A_2=2-s.
\]

In particular \(\alpha=q'A_2\) is in the moment interval. Write 

\[
w_x=(1-s)/q'+A_1-A_2,\qquad w_y=(1-s)/p'+A_2-A_1,\qquad
L=k(\alpha)^\lambda .
\]

Perić and Vuković ([Theorem 5, p. 535](https://files.ele-math.com/articles/mia-12-41.pdf#page=11)) prove the following inequalities for nonnegative measurable functions with finite weighted norms (Lebesgue measure on the positive half-line): 

\[
\int_0^\infty\!\int_0^\infty K(x,y)^\lambda f(x)g(y)\,dx\,dy
 \le L\lVert x^{w_x}f\rVert_p\lVert y^{w_y}g\rVert_q, \tag{1}
\]

\[
\left\lVert y^{-w_y}\int_0^\infty K(x,y)^\lambda f(x)\,dx\right\rVert_{q'}
 \le L\lVert x^{w_x}f\rVert_p. \tag{2}
\]

These are their (28) and (29) under the parameter relation. They ask on the last page whether \(L\) is

> "the best possible one under condition \(p'A_1+q'A_2=2-s\), even if the kernel is \(K(x,y)=(x+y)^{-s}\)?"
>
> [Perić and Vuković (2009), p. 536.](https://files.ele-math.com/articles/mia-12-41.pdf#page=12)

The non-conjugate setting goes back to Bonsall ([1951](https://doi.org/10.1093/qmath/2.1.135)). The negative answer was already implicit in Peachey ([Theorem B2, pp. 401–402](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/874D70C93D3608200141A250C7A16683/S0004972715000921a.pdf/div-class-title-a-sharp-version-of-bonsall-s-inequality-div.pdf#page=5)): absorb the weights into the degree-\(-1\) kernel 

\[
M(x,y)=K(x,y)x^{-w_x/\lambda}y^{-w_y/\lambda}.
\]

Indeed \(w_x+w_y=(1-s)\lambda\) and \(1/p'+w_y=\lambda q'A_2\), so \(\int_0^\infty M(1,z)z^{-1/(\lambda p')}\,dz=k(\alpha)\). The other moment in Peachey's theorem is the same by \(z\mapsto1/z\) and homogeneity. Applying his theorem to \(x^{w_x}f,y^{w_y}g\) gives the improved bound below. His discussion on p. 403 also establishes strict improvement when \(\lambda<1\). We give the reduction and derive the fixed-kernel criterion using published convolution results. No first solution of the historical question is claimed. If \(K=0\) almost everywhere, both least constants are zero.

## Logarithmic reduction

For each \(t>1\) let 

\[
C_t=\left(\frac{t^{1/t}}{(t')^{1/t'}}\right)^{1/2}.
\]

Write \(B(K)\) for the least valid constant in (1).

**Theorem 1.** Under the stated hypotheses, 

\[
0<B(K)\le C_pC_qC_r L<L .
\]

The two inequalities (1) and (2) have the same optimal constant \(B(K)\), and both attain it on nonnegative unit weighted inputs. The factor \(C_pC_qC_r\) is optimal uniformly over the admissible homogeneous kernels, even the symmetric ones. For a fixed kernel, \(B(K)=C_pC_qC_rL\) if and only if 

\[
t\longmapsto [K(1,e^t)e^{(1-q'A_2)t}]^\lambda
\]

 agrees almost everywhere with a positive Gaussian \(A\exp(-a(t-b)^2)\), \(A,a>0\), \(b\in\mathbb R\). For \(K(x,y)=(x+y)^{-s}\), one has \(B(K)<C_pC_qC_rL\).

*Proof.* Put \(a_x=1/p+w_x\), \(a_y=1/q+w_y\). The parameter relation gives 

\[
a_x+a_y=2-s\lambda,\qquad 1-a_y=\lambda(1-\alpha).
\]

With \(x=e^u,\ y=e^v\), define \(F(u)=e^{a_xu}f(e^u)\), \(G(v)=e^{a_yv}g(e^v)\). The positive Jacobian gives 

\[
\lVert F\rVert_p=\lVert x^{w_x}f\rVert_p,\qquad
 \lVert G\rVert_q=\lVert y^{w_y}g\rVert_q .
\]

These transformations are onto the nonnegative \(L^p\) and \(L^q\) classes: the inverses are \(f(x)=x^{-a_x}F(\log x)\) and \(g(y)=y^{-a_y}G(\log y)\). Both substitutions preserve measurable functions and null sets on the respective domains.

Homogeneity gives \(K(e^u,e^v)=e^{-su}K(1,e^{v-u})\). Cancelling the exponential factors using \(a_x+a_y=2-s\lambda\), the left side of (1) becomes 

\[
\int_{\mathbb R}\!\int_{\mathbb R}h(v-u)F(u)G(v)\,du\,dv,\qquad
 h(t)=[K(1,e^t)e^{(1-\alpha)t}]^\lambda. \tag{3}
\]

Since \(\lambda r=1\), the same substitution \(z=e^t\) shows 

\[
\lVert h\rVert_r^r=\int_{\mathbb R} K(1,e^t)e^{(1-\alpha)t}\,dt
           =k(\alpha).
\]

In particular \(\lVert h\rVert_r=L\). This norm is positive: if \(K(1,\cdot)=0\) almost everywhere, the substitution \(y=xz\) and homogeneity make every positive-\(x\) section zero almost everywhere in \(y\), hence \(K=0\) almost everywhere by Fubini. It is finite by the moment hypothesis.

The least constant \(B(K)\) is the supremum of (3) over nonnegative \(F,G\) of unit norm, by scaling. The relation \(1/p+1/q+1/r=2\) permits the classical sharp Young inequality ([Beckner 1975](https://doi.org/10.2307/1970980); [Brascamp and Lieb 1976](https://doi.org/10.1016/0001-8708(76)90184-5)). Applied to convolution by \(h\) from \(L^p\) to \(L^{q'}\), it gives 

\[
B(K)\le C_pC_qC_r L. \tag{4}
\]

For (2), the logarithmic output transformation is multiplication by \(e^{(1/q'-w_y)v}=e^{(1-a_y)v}\) of the unweighted integral at \(y=e^v\). Substituting \(x=e^u\) and cancelling exponents as above yields 

\[
e^{(1-a_y)v}\int_0^\infty K(x,e^v)^\lambda f(x)\,dx
   = \int_{\mathbb R} h(v-u)F(u)\,du .
\]

Thus (2) is precisely the bound on the convolution operator \(T:F\mapsto h*F\) from \(L^p\) to \(L^{q'}\). By Hölder duality its norm equals the supremum in (3), and hence \(B(K)\).

For strictness of the uniform factor, put \(a=1/p'\), \(b=1/q'\), \(c=1/r'\), all positive with \(a+b+c=1\). Since \(a=1-b-c<(1-b)(1-c)\), and cyclically, multiply the three logarithmic inequalities by \(a,b,c\) respectively and add. This gives 

\[
a\log a+b\log b+c\log c
 <
 (1-a)\log(1-a)+(1-b)\log(1-b)+(1-c)\log(1-c).
\]

The difference of the two sides equals \(2\log(C_pC_qC_r)\). Consequently \(0<C_pC_qC_r<1\), proving the strict improvement.

## Attainment and the equality condition

The operator norm is positive: a strictly positive normalized Gaussian \(F\) has strictly positive convolution with the nonzero nonnegative \(h\), because translations and reflection preserve null sets. Young's inequality makes the output norm finite. By Kalachev and Sadov ([Theorem 1, p. 2 of the preprint](https://arxiv.org/pdf/1712.08836v1#page=2)), a convolution operator with kernel in \(L^r\) attains its norm from \(L^p\) to \(L^{q'}\), provided all three exponents are strictly between \(1\) and \(\infty\) and \(1/p+1/r=1+1/q'\). Those conditions are satisfied here. Their theorem allows complex-valued functions; taking the modulus of a maximizing unit input cannot decrease its output norm for nonnegative \(h\), so we have a nonnegative maximizer \(F\). Put \(V=h*F\). The norming dual function 

\[
G=\left(V/\lVert V\rVert_{q'}\right)^{q'-1}
\]

 has \(L^q\) norm one and pairs with \(V\) to give \(\lVert V\rVert_{q'}=B(K)>0\). The inverse logarithmic changes therefore give actual maximizing inputs in both original inequalities.

Now if equality holds in (4), apply the equality theorem of Brascamp and Lieb ([Theorem 13, p. 168, (4.2)](https://doi.org/10.1016/0001-8708(76)90184-5)) to these nonzero convolution inputs. For strictly interior exponents, the nonnegative extremizers are compatible Gaussians; in particular \(h\) must be a positive Gaussian almost everywhere. Conversely, their equality family has convolution inputs with respective quadratic coefficients \(\gamma p'\), \(\gamma r'\), for arbitrary common \(\gamma>0\), centers, and positive amplitudes. For a prescribed \(h(t)=A\exp(-a(t-b)^2)\), take \(\gamma=a/r'\), choose the other input with quadratic coefficient \(\gamma p'\), normalize it in \(L^p\), and take its norming dual output as above. This attains (4). The passage to almost-everywhere representatives does not affect the convolutions or their norms, by translation invariance. This proves the claimed fixed-kernel equality criterion.

## Uniform sharpness and the sum kernel

The equality family includes symmetric homogeneous kernels. For any \(a>0\), set 

\[
K(x,y)=(xy)^{-s/2}
         \exp\big[-(a/\lambda)(\log(y/x))^2\big].
\]

The kernel is symmetric and homogeneous of degree \(-s\). Its moment with exponent \(\beta\) is, after \(z=e^t\), 

\[
\int_{\mathbb R}\exp\big[-(a/\lambda)t^2+
                         (1-\beta-s/2)t\big]\,dt .
\]

It is finite by completing the square, in particular throughout the required moment interval. Its transformed kernel is 

\[
h(t)=\exp[-at^2+\lambda(1-\alpha-s/2)t],
\]

 a positive Gaussian after completing the square again. By the equality criterion, this kernel attains the universal factor. No smaller factor can work for the whole class, even imposing symmetry.

For the special sum kernel \(K=(x+y)^{-s}\) the moment integrand after logarithmic substitution is \(\exp[-s\log(1+e^t)+(1-\beta)t]\). For \(t\le0\) it is at most \(e^{(1-\beta)t}\), and for \(t>0\) it is at most \(e^{(1-\beta-s)t}\). Both tails are integrable when \(1-s<\beta<1\). The transformed log profile is 

\[
\log h(t)=-s\lambda\log(1+e^t)+\lambda(1-\alpha)t.
\]

At \(t=-u\) with \(u\to+\infty\), the logarithmic term is bounded because \(0\le\log(1+e^{-u})\le\log 2\). Consequently \(\log h(-u)\) has at most linear growth in absolute value and cannot equal the strictly quadratic Gaussian logarithm \(\log A-a(-u-b)^2\) with \(a>0\). Any almost-everywhere equality of the positive continuous profiles would be equality everywhere. Thus 

\[
B((x+y)^{-s})< C_pC_qC_r L<L.
\]

The actual numerical optimum for the sum kernel is not determined here. ◻

## The conjugate endpoint

The endpoint \(\lambda=1\), \(1/p+1/q=1\), behaves differently. For any nonnegative \(h\in L^1(\mathbb R)\), Tonelli's theorem writes (3) as 

\[
\int_{\mathbb R} h(t)
   \left(\int_{\mathbb R}F(v-t)G(v)\,dv\right)dt
 \le \lVert h\rVert_1
\]

on unit \(L^p,L^q\) inputs, by Hölder and translation invariance. For positive integers \(N\) let \(F_N=N^{-1/p}1_{[0,N]}\) and \(G_N=N^{-1/q}1_{[0,N]}\). Their norms are one and the inner overlap is \(\max(1-|t|/N,0)\), by intersecting the two translated intervals. It tends to one and is bounded by one; dominated convergence gives trilinear values tending to \(\lVert h\rVert_1\). The endpoint bound is sharp, without a claim that the norm is attained. This interval argument is also given by Kalachev and Sadov ([§5.1, I(B)1, p. 22 of the preprint](https://arxiv.org/pdf/1712.08836v1#page=22)).

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/04067772d09c66a0db49790e8a6b8edd318d8a33/results/analysis/peric-vukovic-nonconjugate-hilbert-sharpness/lean) verifies the actual two weighted inequalities, the logarithmic reduction and the optimal bound, strictness and Gaussian equality criterion, the symmetric witness, the strict sum-kernel bound, and the conjugate endpoint. It uses two explicit established inputs: the sharp Young theorem with its equality description of Beckner and Brascamp–Lieb, and ordinary Young boundedness together with Kalachev–Sadov's interior convolution maximizer theorem. Their application to the exponents and kernel is justified above. The real \(L^p\) representatives of the nonnegative extended-real integrals are also checked. The earlier Mathlib formalizations of convolution ([Floris van Doorn, 2022](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Convolution.lean); [David Ledvinka, 2025](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/LConvolution.lean)) provide general convolution operations and their properties. The cited sharp equality and maximizer theorems are not proved in this note's Lean formalization.

## AI Usage

OpenAI Dot developed the logarithmic transfer and the original compactness argument. Subsequent literature checking identified Peachey's answer and Kalachev and Sadov's earlier attainment theorem. The revision uses these established results and formalizes their application to the weighted inequalities.

## AI Reviewers

Separate AI reviewers checked the original and revised mathematical arguments, primary sources, the precise established mathematical inputs and the formal coverage. The reviewer of this revision rebuilt all seventeen Lean modules. No human expert review is claimed.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/analysis/peric-vukovic-nonconjugate-hilbert-sharpness/note.pdf) gave an independent compactness proof of fixed-kernel attainment. This revision credits the earlier Kalachev–Sadov theorem and uses it directly, includes the operator form explicitly, and replaces the derivative test for the sum kernel by its logarithmic growth. The mathematical conclusions and their scope are unchanged.

## References

1. William Beckner. Inequalities in Fourier analysis. *Annals of Mathematics*, 102(1):159–182, 1975. [10.2307/1970980](https://doi.org/10.2307/1970980)
2. F. F. Bonsall. Inequalities with non-conjugate parameters. *Quarterly Journal of Mathematics*, 2:135–150, 1951. [10.1093/qmath/2.1.135](https://doi.org/10.1093/qmath/2.1.135)
3. Herm Jan Brascamp and Elliott H. Lieb. Best constants in Young's inequality, its converse, and its generalization to more than three functions. *Advances in Mathematics*, 20(2):151–173, 1976. [10.1016/0001-8708(76)90184-5](https://doi.org/10.1016/0001-8708(76)90184-5)
4. Gleb V. Kalachev and Sergey Yu. Sadov. On maximizers of a convolution operator in \(L_p\)-spaces. *Sbornik: Mathematics*, 210(8):1129–1147, 2019. [10.1070/SM9099](https://doi.org/10.1070/SM9099) · [arXiv:1712.08836v1](https://arxiv.org/abs/1712.08836v1)
5. T. C. Peachey. A sharp version of Bonsall's inequality. *Bulletin of the Australian Mathematical Society*, 92(3):397–404, 2015. [10.1017/S0004972715000921](https://doi.org/10.1017/S0004972715000921)
6. Ivan Perić and Predrag Vuković. Hardy–Hilbert's inequality with general homogeneous kernel. *Mathematical Inequalities & Applications*, 12(3):525–536, 2009. [10.7153/mia-12-41](https://doi.org/10.7153/mia-12-41)
