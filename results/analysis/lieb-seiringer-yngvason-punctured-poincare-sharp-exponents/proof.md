# Sharp puncture-volume exponents in Poincaré inequalities (2002)

**Original question.** Lieb, Seiringer and Yngvason, *Poincaré inequalities in punctured domains*, [2002 preprint p. 4 Remark 4](https://arxiv.org/pdf/math/0205088v1#page=4), [published Annals 158 (2003), p. 1078 Section 5, second bullet](https://annals.math.princeton.edu/wp-content/uploads/annals-v158-n3-p09.pdf#page=12). Determine the optimal volume exponent in the two missing regimes, in the stronger revised equation.

## Formulation and main theorem

For a bounded connected open \(\Omega\subset\mathbb R^n\) with the source's cone property (every point is the vertex of a spherical cone contained in \(\Omega\) of fixed height and angle), \(A\in L^\infty(\Omega;\mathbb R^n)\), write \(D_A f=\nabla f+iAf\) and
\[
E=E_A^{p,q}=\inf_{0\ne f\in W^{1,p}(\Omega)}\frac{\|D_A f\|_{p}}{\|f\|_q}.
\]
Let \(M=M_A^{p,q}\) be the minimizing cone, including zero without changing distance, and \(d_A^q(f)=\inf_{\phi\in M}\|f-\phi\|_q\). With the paper's restrictions \(\max(1,qn/(n+q))<p\le\infty\), interpreted as \(p>n\) for \(q=\infty\), their Theorem2 gives the best constant \(S=S_\delta^{p,q}\) in
\[
 \|D_A f\|_p\ge (E+1/S)\|f\|_q\qquad\text{if }d_A^q(f)\ge\delta\|f\|_q,\quad0<\delta\le1.
\tag{A}
\]
Interpret an empty constraint class as vacuous. In any nonzero admissible case, \(0<S<\infty\), as follows from the energy gap, plus evaluating the inequality at any nonzero admissible \(f\). The source's Eq(8) asks for \(\alpha\) such that, for every \(\varepsilon>0\), there exists \(C>0\) depending on \(\Omega,A,p,q,\delta,\varepsilon\), but independent of measurable \(\Gamma\subset\Omega\) and \(f\in W^{1,p}\) satisfying the distance condition,
\[
 \|D_A f\|_{L^p(\Omega\setminus\Gamma)}
   +C|\Gamma|^\alpha\|D_Af\|_{L^p(\Gamma)}
 \ \ge\ (E+(S+\varepsilon)^{-1})\|f\|_{L^q(\Omega)}.
\tag{B}
\]

**Theorem.** The universally optimal exponent in (B) is
\[
 \alpha_*(n,p,q)=
 \begin{cases}
 1-1/p,&1\le q<n/(n-1),\\
 1/n-1/p,&q=\infty ,
 \end{cases}
\]
where \(n/(n-1)=\infty\) for \(n=1\); \(1/\infty=0\). Each value is attained as a valid estimate uniformly for all source domains and fields and cannot be increased in that universal class (already \(A=0\) and a cube fail). No assertion that every individual magnetic field/domain has every sharpness witness. Combined with the authors' known sharp middle regime, this yields \(\alpha_*=\min(1,1/n+1/q)-1/p\) for every \(q\) in the source range.

### Finite low q: sharpness by a thin separator

For finite \(1\le q<n/(n-1)\) the authors' Theorem3 already gives (B) with \(r=1\), hence \(\alpha=1-1/p\). Thus only sharpness remains.
Take \(\Omega=(-1,1)^n\), \(A=0\), \(\Gamma_h=\{|x_1|<h\}\) within \(\Omega\), \(0<h<1/2\), and
\[
 f_h(x)=\max(-1,\min(1,x_1/h)).
\]
This is Lipschitz, with weak derivative supported in the slab, where its gradient has norm \(1/h\) almost everywhere. The minimizing cone for \(A=0\) is the space of constants, \(E=0\). By reflection \(x_1\mapsto -x_1\), for any complex constant \(c\), convexity of \(z\mapsto |z|^q\) gives
\[
 \int_\Omega |f_h-c|^q
 =\tfrac12\int_\Omega(|f_h-c|^q+|-f_h-c|^q)
 \ge \int_\Omega |f_h|^q.
\]
Equality at \(c=0\) shows \(d_0^q(f_h)=\|f_h\|_q\), even if the cone excludes zero since nonzero constants approach it. Thus the admissibility condition holds for \(\delta=1\), or any fixed smaller \(\delta>0\). The right side in (B) stays bounded below by a positive constant as \(\|f_h\|_q\to2^{n/q}\); by source Theorem2, fixed \(\Omega,A,p,q,\delta,\varepsilon\) give fixed finite \(S\). However the left side is
\[
 C(2^n h)^\alpha(2^n h)^{1/p}/h
 = O(h^{\alpha-(1-1/p)})
\]
with the same convention for \(p=\infty\). It vanishes when \(\alpha>1-1/p\). This contradicts (B). This also proves optimality of the earlier v1 Corollary1 with the ordinary centering functional \(g=|\Omega|^{-1}\), since \(f_h\) has average zero. The same witness refutes larger powers even if the hole-gradient norm is replaced by the full-domain one.

### Supremum norm endpoint: localized cone estimate

Fix \(p>n\) including infinity and let \(\alpha=1/n-1/p>0\). We first prove the following estimate, in a form that permits two different holes for two functions.

For each \(x\in\Omega\), choose the truncated cone \(C_x^\rho\subset \Omega\) of radius \(\rho\) and solid angle \(\sigma_0>0\) supplied by the cone property, \(0<\rho\le\rho_0\) independent of \(x\). For any smooth \(u\) on \(\Omega\), integrate its difference along rays and then average:
\[
\begin{aligned}
 \left|u(x)-\frac1{|C_x^\rho|}\int_{C_x^\rho}u\right|
 &\le \frac{n}{\sigma_0\rho^n}\int_{\text{directions}}\int_0^\rho
       t^{n-1}\int_0^t|\nabla u(x+s\theta)|\,ds\,dt\,d\theta\\
 &\le \sigma_0^{-1}\int_{C_x^\rho}
      |x-y|^{1-n}|\nabla u(y)|\,dy.
\end{aligned}
\tag{C}
\]
The ray calculation also holds in dimension one, where one of the two interval directions is chosen, \(n=1\), and the kernel is 1. For a measurable \(G\subset\Omega\), Hölder's inequality and integration of the radial decreasing kernel yield
\[
\begin{aligned}
 \int_{C_x^\rho\setminus G}|x-y|^{1-n}|\nabla u(y)|dy
 &\le c_{n,p}\rho^{1-n/p}\|\nabla u\|_{L^p(\Omega\setminus G)},\\
 \int_{C_x^\rho\cap G}|x-y|^{1-n}|\nabla u(y)|dy
 &\le c_{n,p}|G|^{1/n-1/p}\|\nabla u\|_{L^p(G)} .
\end{aligned}
\tag{D}
\]
Indeed for \(p'=p/(p-1)\) (1 when \(p=\infty\)), \((n-1)p'<n\); the integral of \(|x-y|^{-(n-1)p'}\) over any set of volume \(m\) is at most that over the centered ball of volume \(m\). This follows by moving the mass outside the ball into the unfilled part of that ball, whose kernel is no smaller. Taking the \(1/p'\)-power gives \(c\, m^{1/p'-(n-1)/n}=c\,m^{1/n-1/p}\). For the first bound use radius \(\rho\), equivalently \(m\le \omega_n\rho^n\). Both constants depend only on indicated parameters.

Consequently, for any pair \(u,v\) and measurable sets \(G_u,G_v\), apply (C) to \(u-v\), use the same cone for both functions, use the triangle inequality for gradients in the cone, and apply (D) to each:
\[
\begin{split}
 \|u-v\|_{\infty}\le
 C_0 \rho^{-n}\|u-v\|_1
 + C_1 \rho^{1-n/p}
   [\|\nabla u\|_{p,\Omega\setminus G_u}+\|\nabla v\|_{p,\Omega\setminus G_v}]\\
 + C_1[|G_u|^\alpha\|\nabla u\|_{p,G_u}
             +|G_v|^\alpha\|\nabla v\|_{p,G_v}].
\end{split}
\tag{E}
\]
The constants are independent of \(x,u,v,G_u,G_v,\rho\). To justify (C) for Sobolev functions without boundary regularity, choose \(p_0\in(n,p]\) finite (if \(p<\infty\) use \(p_0=p\)). The Meyers–Serrin density theorem gives smooth functions approximating in \(W^{1,p_0}(\Omega)\). For smooth differences, (C) with Hölder over the whole cone and any fixed \(\rho\) gives a uniform norm bound by the \(W^{1,p_0}\) norm, so the approximants converge uniformly to the continuous representative. Their gradient integrals against the cone kernel converge uniformly by the full-cone Hölder estimate, and averages converge by uniform convergence. Hence (C) holds for the limiting representative with the weak gradient, and one may estimate it by (D) with the actual \(p\), including infinity. No Lipschitz boundary or extension operator required. The same proof applies to complex functions.

### Supremum norm endpoint: proof of (B) with the optimal ordinary constant

Suppose (B) fails for \(\alpha=1/n-1/p\), fixed admissible \(\Omega,A,p,q=\infty,\delta,\varepsilon>0\). Taking the candidate constant \(C=j\) and normalizing gives \(f_j\in W^{1,p}(\Omega)\), measurable \(\Gamma_j\), \(\Lambda_j=\Omega\setminus\Gamma_j\), with
\[
 \|f_j\|_\infty=1,\quad d_A^\infty(f_j)\ge\delta,\quad
 \|D_A f_j\|_{p,\Lambda_j}+j|\Gamma_j|^\alpha\|D_Af_j\|_{p,\Gamma_j}
 < B:=E+(S+\varepsilon)^{-1}<E+S^{-1}.
\tag{F}
\]
If a subsequence of holes has volumes bounded below away from zero, its \(D_A f_j\) hole norm tends to zero by (F), and the triangle inequality gives \(\limsup\|D_Af_j\|_p\le B\), contradicting (A). Thus \(|\Gamma_j|\to0\).

By (F),
\[
 \|\nabla f_j\|_{p,\Lambda_j}\le B+\|A\|_\infty|\Omega|^{1/p}
\]
is bounded, and
\[
 |\Gamma_j|^\alpha\|\nabla f_j\|_{p,\Gamma_j}
 \le B/j+\|A\|_\infty|\Gamma_j|^{1/n}\longrightarrow0.
\tag{G}
\]
In particular, \(\|\nabla f_j\|_{1,\Gamma_j}\le
|\Gamma_j|^{1-1/n}\,|\Gamma_j|^\alpha\|\nabla f_j\|_{p,\Gamma_j}\to0\).
The outside \(L^1\) gradient norms are bounded by Hölder. The normalized functions therefore have a bounded \(W^{1,1}(\Omega)\) norm.

For clarity no compactness theorem for potentially rough cone domains is needed here. On any compact cube in \(\Omega\), the standard local Rellich theorem for \(W^{1,1}\) gives a strongly \(L^1\)-convergent subsequence. A countable exhaustion of \(\Omega\) by finite unions of such interior cubes, followed by diagonal selection, gives local \(L^1\) convergence. Since all \(\|f_j\|_\infty=1\) and \(|\Omega|<\infty\), the uncovered volume on the exhaustion goes to zero and the subsequence is Cauchy in all of \(L^1(\Omega)\).

Apply (E) with \(u=f_j,v=f_k,G_u=\Gamma_j,G_v=\Gamma_k\). First choose \(\rho\) sufficiently small so that the middle term is uniformly as small as desired, using \(1-n/p>0\). Then let \(j,k\to\infty\) on the subsequence; the first term vanishes by \(L^1\) Cauchy and the last by (G). It is Cauchy in \(L^\infty(\Omega)\), with limit \(f\) satisfying \(\|f\|_\infty=1\) and \(d_A^\infty(f)\ge\delta\) by the 1-Lipschitz property of distance to the fixed set \(M\).

The fields \(g_j=\mathbf 1_{\Lambda_j}D_A f_j\) are bounded in \(L^p\) by \(B\). By weak compactness for finite \(p>1\), or weak-* sequential compactness for \(p=\infty\) (the \(L^1\) predual is separable), a further subsequence converges weakly or weak-* to \(g\) with \(\|g\|_p\le B\). The discarded fields on \(\Gamma_j\) tend to zero in \(L^1\), by the same estimate following (G) with \(D_Af_j\) in place of \(\nabla f_j\). Hence for every compactly supported smooth test function, distributional convergence and \(f_j\to f\) uniformly show \(g=D_A f\). Since \(f\in L^\infty\) and \(A\) is bounded, \(\nabla f=g-iAf\in L^p\), so \(f\in W^{1,p}\). The original-domain (A) now yields
\[
 E+1/S\le \|D_A f\|_p\le B<E+1/S,
\]
a contradiction. This proves the claimed endpoint with the exact source's near-optimal constant, not an unspecified Poincaré coefficient.

The earlier v1 ordinary (A=0) centering version also follows. For \(g_0\in L^{p'}\) with \(\int_\Omega g_0=1\), set \(u=f-\int fg_0\). Then \(\int ug_0=0\); for every complex constant \(c\), \(|c|=|\int(c-u)g_0|\le \|g_0\|_1\|u-c\|_\infty\), hence \(d_0^\infty(u)\ge(1+\|g_0\|_1)^{-1}\|u\|_\infty\). Apply (B) to \(u\) with this \(\delta\) and \(A=0\). This gives a valid constant in v1 Corollary1 exactly at the claimed exponent. The factor \(|\Omega|^{-\alpha}\) in the v1 expression is absorbed into the constants.

### Supremum norm endpoint: sharpness

Take \(\Omega=(-2,2)^n\), \(A=0\), distinct interior centers \(a,b\) and \(h\) sufficiently small that balls of radius \(h\) about \(a,b\) are disjoint and contained in \(\Omega\). Let \(\psi(x)=\max(1-|x|,0)\), and let
\[
 f_h(x)=\psi((x-a)/h)-\psi((x-b)/h),\qquad
 \Gamma_h=B(a,h)\cup B(b,h).
\]
Its essential range includes both endpoints \(-1,1\) in the sense of essential supremum and infimum, so its distance in \(L^\infty\) to any complex constant is at least 1, and is exactly 1 for the zero constant. Thus the distance hypothesis holds even at \(\delta=1\). Its weak gradient vanishes off \(\Gamma_h\), and \(\|\nabla f_h\|_p=(2\omega_n)^{1/p}h^{n/p-1}\) for finite \(p\), \(h^{-1}\) for infinity. Therefore the proposed left side with exponent \(\alpha'>1/n-1/p\) is \(O(h^{n\alpha'+n/p-1})\to0\), impossible since the right side is a fixed positive number. This same witness has zero ordinary mean and also proves sharpness of the v1 ordinary version. It is also a counterexample to any improvement with the full-domain gradient in place of the hole gradient.

## The separately posed squared-energy conjecture in one dimension

The v1 p8 Remark2 conjectures Eq(22) with exponent 2 instead of 1 in dimension \(n=1\). The final p1078 Corollary3 Remark1 specifically conjectures the same exponent in Eq(39), which has an added ground-state cross term and a different right-side norm. Both statements are false; the threshold 1 in the source's established inequalities is optimal. To see the first, specialize the slab proof to \(\Omega=(-1,1)\), \(p=q=2,A=0\), \(\Gamma_h=(-h,h)\). Then
\[
 \|\nabla f_h\|_{2,\Omega\setminus\Gamma_h}^2=0,\qquad
 |\Gamma_h|^\gamma\|\nabla f_h\|_{2,\Gamma_h}^2= (2h)^\gamma(2/h)\to0 \quad(\gamma>1),
\]
where \(d_0^2(f_h)=\|f_h\|_2\to\sqrt2\); the nonzero right side of Eq(22) contradicts this. The authors already prove exponent 1 (v1 p8).
For the final Eq(39), choose the normalized ground eigenfunction \(\phi_A=2^{-1/2}\) and \(g=2^{-1/2}\), so \(\int g\phi_A=1\), \(\int f_hg=0\), \(D_A\phi_A=0\) and \(E_A^{2,2}=0\). The additional cross term therefore vanishes exactly. The right side is \((S^g+\varepsilon)^{-1}\|f_h\|_2^2\), a strictly positive limiting quantity with fixed constants. The preceding calculation refutes any \(\gamma>1\). At exponent 1 the source's final Eq(39) itself applies, so this is fully sharp, not just a failure at gamma 2.


The earlier ordinary low-(q) version accepts (p=1); its exponent (0) is sharp by the same thin separator. The excluded magnetic critical (p=1) question is not addressed.

## Scope and credit

The source proved the finite low-q upper estimate and the sharp middle regime; their conjectured squared exponent is a linked companion, not counted independently. The endpoint argument uses classical cone potential averaging and Sobolev compactness while retaining the source's near-optimal ordinary-domain constant. A separate OpenAI Dot researcher independently reviewed the mathematics, primary-source scope and priority. Research led by OpenAI Dot. No human peer review or formal verification is claimed.

