# Open Numerical Discs for Nonperiodic Automorphic Composition Operators (2000)

## Original questions

For an automorphism \(\varphi\) of the unit disk, let \(C_\varphi f=f\circ\varphi\) on \(H^2\), and write \(W(T)\) and \(w(T)\) for the numerical range and radius of an operator. Bourdon and Shapiro ([2000](https://doi.org/10.1006/jmaa.2000.7072)) established circular numerical-range closures for the infinite-order automorphisms. Their explicit conjecture after the antipodal hyperbolic case is:

> “We conjecture that the numerical range of any composition operator induced by a hyperbolic automorphism is an open disc.”
>
> [Bourdon–Shapiro (2000), author PDF, p. 11](https://users.math.msu.edu/users/shapiro/pubvit/Downloads/Automorphic/Automorphic.pdf#page=11)

On p. 9 they also leave open the open-versus-closed choice for parabolic automorphisms, and on p. 3 they ask which points of the boundary circle of the numerical range belong to it for an aperiodic elliptic automorphism not fixing zero. These questions concern unweighted operators. The May 28, 2000 preprint ([p. 21](https://users.math.msu.edu/users/shapiro/pubvit/downloads/whatis/whatis.pdf#page=21)) is an earlier version of the nonelliptic question.

### Theorem

If \(\varphi\) is a disk automorphism of infinite order with \(\varphi(0)\ne0\), then 

\[W(C_\varphi)=\{z:|z|<w(C_\varphi)\}.\]

 Thus every hyperbolic or parabolic automorphism gives an open disc, and no point of the boundary circle is attained for an aperiodic elliptic automorphism not fixing zero. The already-known exception of an irrational rotation fixing zero has the open unit disc together with \(\{\varphi'(0)^n:n\ge0\}\).

## Transfer from the boundary space

Let \(C\) also denote the bounded composition operator on full \(L^2(\mathbb T,m)\), where \(m\) is normalized arc measure. Every infinite-order automorphism admits a nonconstant inner function \(B\) with \(B\circ\varphi=cB\), \(|c|=1\). For elliptic automorphisms take a disk automorphism sending the fixed point to zero. For the other cases take the Blaschke product with zeros \(\varphi^k(0)\), \(k\in\mathbb Z\). Indeed, in a right-half-plane conjugacy, put \(p=\tau(0)=x+iy\), \(x>0\). The parabolic orbit has coordinates \(p+ikb\), \(b\in\mathbb R\setminus\{0\}\), and the hyperbolic orbit has coordinates \(r^kp\), \(r>1\). The identity 

\[1-|\tau^{-1}(u)|^2=\frac{4x\operatorname{Re}u}{|u+\overline p|^2}\]

 gives respectively \(O(k^{-2})\) and \(O(r^{-|k|})\), proving the Blaschke condition. Precomposing a normalized Blaschke factor by \(\varphi\) gives a unimodular constant times the factor at its preimage zero. Applying this to finite products, and taking a convergent subsequence of their accumulated phases, proves the eigenfunction relation, since the reindexed normalized Blaschke products converge locally uniformly.

For \(g\in L^2\), let \(P_-\) project onto negative Fourier modes. Then \(\|P_-(B^ng)\|_2\to0\): for a Laurent polynomial this follows from local uniform convergence \(B^n\to0\), and extension to all \(g\) follows by density and the isometry of multiplication by \(B^n\). Choose \(n_j\to\infty\) with \(c^{n_j}\to1\). For unit \(g\) the normalized vectors \(P_+(B^{n_j}g)\) differ in norm from \(B^{n_j}g\) by \(o(1)\), and 

\[\langle C B^{n_j}g,B^{n_j}g\rangle
 =c^{n_j}\langle Cg,g\rangle .\]

 Consequently the closures of the full \(L^2\) and Hardy numerical ranges coincide.

In boundary coordinates let \(\chi\) be the conjugate map and write its harmonic measure as \(h\,d\nu\), with \(\nu\) a \(\chi\)-invariant measure. Multiplication by \(\sqrt h\) gives the equivalent operator 

\[Tg(t)=a(t)g(\chi t),\qquad a(t)=\sqrt{h(t)/h(\chi t)}>0.\]

 Since \(|\langle Tg,g\rangle|\le\langle T|g|,|g|\rangle\), the common numerical radius \(R\) is the top of \(J=(T+T^*)/2\). Moreover \(R>1\) if \(\varphi(0)\ne0\): in the original full boundary space \(C1=1\), whereas \(C^*1=P_{\varphi(0)}\), the nonconstant Poisson density. If \(R=1\), the unit vector \(1\) attains the top of \((C+C^*)/2\), making \(C^*1=1\), a contradiction. This strict lower bound is also implied by the estimate in ([Section 5.2](https://users.math.msu.edu/users/shapiro/pubvit/Downloads/Automorphic/Automorphic.pdf#page=15)). The known circularity results in ([2000](https://doi.org/10.1006/jmaa.2000.7072)), or the phase rotations below, give a closed disc of radius \(R\) as the closure. A convex set with this closure contains its interior. It remains to exclude every boundary value.

## Nonelliptic orbit matrices

Choose the half-plane conjugacy above; its boundary coordinate \(it\), \(t\in\mathbb R\), has density 

\[\frac{x}{\pi D(t)}\,dt,\qquad D(t)=x^2+(t-y)^2.\]

 In the parabolic case reflection of the real boundary coordinate if necessary allows \(\chi(t)=t+b\), \(b>0\). In the hyperbolic case \(\chi(t)=rt\), \(r>1\). For translations write \(t=t_0+kb\), \(0\le t_0<b\), and for dilations write \(t=r^kt_0\), \(t_0\in[1,r)\cup(-r,-1]\). Both decompositions are disjoint up to null sets. In the first case multiply the \(k\)-th orbit coordinate by \(\sqrt{x/(\pi D(t_0+kb))}\); in the second by \(\sqrt{x r^k/(\pi D(r^kt_0))}\). The change of variables in the integral of the squared norm gives a unitary direct integral of bilateral weighted shifts 

\[(S_t v)_k=a_k(t)v_{k+1}\]

 on \(\ell^2(\mathbb Z)\), with weights 

\[\begin{split}
 a_k(t)&=\sqrt{\frac{D(t+(k+1)b)}{D(t+kb)}}\quad\text{(translation)},\\
 a_k(t)&=\sqrt{\frac{D(r^{k+1}t)}{rD(r^kt)}}\quad\text{(dilation)}.
 \end{split}\]

 In each fiber diagonal multiplication by \(e^{ik\alpha}\) rotates the numerical range through every angle. Thus it suffices to exclude attainment of \(R\) for the full boundary operator. This would give an eigenvector at \(R\) of the Hermitian part, hence eigenvectors on a positive-measure set of phases for the real Jacobi matrices \(J_t\) having zero diagonal and off-diagonal \(a_k(t)/2\) between \(k,k+1\).

#### Above the limiting edge.

The squares of the weights are rational functions of a complex phase \(z\). Exclude their zeros and poles: \(y\pm ix-kb\) for translations, or \((y\pm ix)r^{-k}\) and \(0\) for dilations. These points are discrete in \(\mathbb C\), respectively \(\mathbb C\setminus\{0\}\). A compact interval of real phases can be connected by a simple curve to any desired nonexcluded phase, meeting the interval only at an endpoint, and the union placed in a thin simply connected neighborhood avoiding the excluded points. On such a neighborhood choose analytic square roots, positive on the real starting interval. The squared weights tend locally uniformly to \(1\) at both ends \(k\to\pm\infty\) for translations and to \(1/r,r\) at the negative and positive ends for dilations. On compact connected subneighborhoods the tails of the chosen square roots have the corresponding positive limits, since the squares there lie in small discs about positive constants.

The resulting complex symmetric tridiagonal family \(J_z\) is holomorphic in operator norm and differs compactly from the fixed step Jacobi matrix \(J_*\) with the limiting off-diagonals. Indeed the remainder is a locally uniform limit of finite-support holomorphic matrices. Its step matrix satisfies \(\|J_*\|\le1\) in the parabolic case, and \(\|J_*\|\le\sqrt r\) in the hyperbolic case. In the latter case \(R\ge\sqrt r\), as constant unit vectors on long orbit blocks far out on the positive tail give Rayleigh quotients arbitrarily close to \(\sqrt r\).

If \(R\) exceeds the respective bound, \(R-J_z\) is a fixed invertible operator times identity plus a holomorphic compact perturbation. In the parabolic case, choose the final phase with large \(|\operatorname{Im}z|\). The ratios 

\[\frac{D(z+(k+1)b)}{D(z+kb)}
 =\prod_{\pm}\left(1+\frac b{z+kb-y\pm ix}\right)\]

 tend uniformly in \(k\) to \(1\) as \(|\operatorname{Im}z|\to\infty\); hence \(\|J_z\|\le\sup_k|a_k(z)|<R\) there. In the hyperbolic case take a real final phase of sign opposite to \(y\), or either sign if \(y=0\). The identity 

\[r^2D(t)-D(rt)=(r^2-1)(x^2+y^2)-2yt\,r(r-1)\]

 is strictly positive when \(yt\le0\), so all weights there have modulus less than \(\sqrt r\). This estimate is independent of the continued square-root signs. Thus \(R-J_z\) is invertible at the final phase in either case. By the analytic Fredholm theorem its noninvertibility set is discrete in the chosen connected neighborhood. The real phases where \(J_t\) has eigenvalue \(R\) therefore form a null set. The parabolic case is complete because \(R>1\).

#### At the hyperbolic edge.

For each nonzero real phase, \(a_k(t)=\sqrt r(1+O(r^{-k}))\) as \(k\to+\infty\). If \(R=\sqrt r\) and \(J_tv=Rv\), \(v\in\ell^2\), the recurrence becomes 

\[v_{k+1}-2v_k+v_{k-1}=g_k,\qquad
 |g_k|\le K r^{-k}(|v_{k+1}|+|v_{k-1}|).\]

 Since both \(v_k\) and its first difference tend to zero, two summations from infinity give 

\[v_k=\sum_{j\ge k+1}(j-k)g_j.\]

 These sums converge absolutely. With \(M_k=\sup_{j\ge k}|v_j|\) we obtain \(|v_k|\le K' r^{-k}M_k\), and the same inequality at every subsequent index implies \(M_k\le K' r^{-k}M_k\). Thus the tail vanishes, and backward propagation in the recurrence gives \(v=0\). This excludes an edge eigenvector for every phase and finishes both nonelliptic cases.

## Aperiodic elliptic boundary

Conjugate \(\varphi\) by a disk automorphism \(\tau\) to an irrational rotation \(w\mapsto\omega w\). Put \(a=\tau(0)\ne0\) and 

\[D(w)=1+|a|^2-\overline a w-a/w,\quad |w|=1.\]

 The harmonic measure is \(d\mu=(1-|a|^2)D(w)^{-1}dm(w)\). Suppose a unit Hardy vector attains \(R e^{i\theta}\); put \(g=f\circ\tau^{-1}\in H^2\). A nonzero Hardy function has nonzero boundary values almost everywhere. Positivity gives 

\[R=\left|\int g(\omega w)\overline{g(w)}\,d\mu\right|
 \le\int |g(\omega w)||g(w)|\,d\mu\le R.\]

 Equality in the first inequality says the boundary phase \(g/|g|\) is an eigenfunction of the irrational rotation with eigenvalue \(e^{i\theta}\). By Fourier coefficients it is \(c_0 w^n\) for an integer \(n\), \(|c_0|=1\). Thus \(g=c_0w^n u\) with \(u=|g|\) real nonnegative. Its Fourier coefficients vanish below \(-n\), hence by reality also above \(n\). If \(n<0\), its mean vanishes, impossible for nonzero nonnegative \(u\). So \(u\) is a real trigonometric polynomial of some degree \(d\le n\).

Equality in the second inequality makes \(u\) an eigenfunction at \(R\) of the full Hermitian part. The adjoint of the full rotation on \(L^2(\mu)\) is inverse rotation weighted by \(D(w)/D(\omega^{-1}w)\), so 

\[2R u(w)D(\omega^{-1}w)
 =u(\omega w)D(\omega^{-1}w)+D(w)u(\omega^{-1}w).\]

 Compare the highest Laurent coefficient, of \(w^{d+1}\), dividing by \(-\overline a\,\omega^{-1}u_d\ne0\). This yields \(2R=\omega^d+\omega^{1-d}\), impossible as \(R>1\). Thus no boundary point is attained in this case either.

## A certified formula for the radius

There is also a quantitative answer to the source's request for better radius information. For all three conjugacies choose the invariant measure \(\nu\) as Lebesgue measure for translations, \(dt/|t|\) for dilations, or normalized arc measure for rotations, and use the positive weight \(a(t)=\sqrt{h(t)/h(\chi t)}\) above. Each nonfixed boundary orbit of every infinite-order automorphism has distinct iterates. For \(N\ge2\) form the \(N\)-by-\(N\) real Jacobi matrix \(J_N(t)\) with zero diagonal and successive off-diagonals \(a(\chi^kt)/2\), \(0\le k<N-1\). Set 

\[R_N=\sup_t\lambda_{\max}(J_N(t)).\]

 Then 

\[R_N\le R\le \frac N{N-1}R_N,\qquad R=\lim_{N\to\infty}R_N.\]

 For the lower bound choose a small interval \(I\) around any nonfixed phase, with the translates from \(\chi^{-1}I\) through \(\chi^NI\) disjoint. On \(\chi^k I\), \(0\le k<N\), put a unit real top eigenvector coordinate divided by \(\sqrt{\nu(I)}\), and zero elsewhere. Its norm is one and its quadratic form tends to \(\lambda_{\max}(J_N(t))\) as \(I\) shrinks. For the upper bound sum the \(N-1\) adjacent terms of the quadratic form over orbit windows, integrating against invariant \(\nu\). Every term of the full quadratic form is counted \(N-1\) times, and the sum of squared window norms is \(N\|g\|^2\). The matrix bound by \(R_N\) gives the inequality. The matrices are explicit continuous one-variable families, including their limiting endpoint phases: for translations both infinity limits have weights \(1\); for dilations the zero and infinity limits have weights \(1/\sqrt r,\sqrt r\); for rotation the phase circle is compact. Thus finite-dimensional maxima give the radius with relative error at most \(1/(N-1)\). This is an exact convergent characterization, not an elementary closed-form expression.

## Related Work

The circularity results and canonical antipodal case are due to Bourdon and Shapiro ([2000 article](https://doi.org/10.1006/jmaa.2000.7072), [May 2000 preprint](https://users.math.msu.edu/users/shapiro/pubvit/downloads/whatis/whatis.pdf)). Matache ([2012](https://doi.org/10.1216/RMJ-2012-42-1-235)) extended circularity for certain inner symbols. Gunatillake, Jovovic and Smith ([2014](https://doi.org/10.1016/j.jmaa.2013.11.042)) still identify the open-versus-closed issue for unweighted nonelliptic automorphisms after their weighted circularity theorem. Their general weighted problem is different. Fatehi ([2019](https://doi.org/10.1016/j.jmaa.2019.04.072)) treats numerical ranges of weighted composition operators including elliptic symbols; its full text could not be inspected, so our priority assessment for the elliptic boundary clause retains this limitation. The order-two and finite-order elliptic questions and the separate zero-inclusion problem are not claimed here. The present argument uses the classical analytic Fredholm theorem, direct integrals, and Hardy-space uniqueness. Targeted searches did not locate an earlier equivalent solution to the precise boundary-attainment questions.

## AI Usage

OpenAI Dot developed the orbit-transfer, analytic-Jacobi and elliptic-phase arguments and prepared the exposition.

## AI Reviewers

An independent OpenAI Dot mathematical reviewer checked the source and proofs, including the orbit decomposition, complex-phase Fredholm argument, spectral-edge recurrence, and elliptic Laurent coefficient. No human peer review or formalization is claimed.
