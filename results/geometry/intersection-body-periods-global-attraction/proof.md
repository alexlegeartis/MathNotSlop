# The question

For a star body $K\subset\mathbb R^d$, write $\rho_K(u)$ for its positive continuous radial function. The intersection body $IK$ has radial function $$\rho_{IK}(u)=|K\cap u^\perp|_{d-1},\qquad u\in S^{d-1}.$$ Fish, Nazarov, Ryabogin and Zvavitch consider the classes of origin-symmetric star bodies modulo invertible linear maps in their 2010 preprint, published in 2011. After noting that the ball class is fixed, they ask whether there are any other fixed or periodic classes for $d\ge3$ (Fish et al. 2011, 2630). Thus periodicity means $I^mK=AK$ for some $m\ge1$ and $A\in GL(d)$, not necessarily a dilation. They prove local attraction to the ball.

Milman, Shabelman and Yehudayoff prove that $I^2K$ is a positive dilate of $K$ if and only if $K$ is a centered ellipsoid (Milman, Shabelman, and Yehudayoff 2025, Theorem 1.1). They identify arbitrary periodicity as a remaining part of the question. Spektor’s subsequent local analysis also leaves the global higher-period problem open (Spektor 2026, sec. 6.2). The argument below supplies the reduction to two iterates.



**Theorem 1**. *For $d\ge3$, the Euclidean-ball class is the only periodic class of origin-symmetric star bodies modulo $GL(d)$. Moreover, for every $\varepsilon>0$ there is an $N=N(d,\varepsilon)$ such that every origin-symmetric convex body $K$ satisfies $d_{\mathrm{BM}}(I^jK,B_d)<1+\varepsilon$ for $j\ge N$.*



# A strict monotone ratio

Use probability measure on the sphere and on every equator, and let $R f(u)$ be the equatorial average of $f$ over $S^{d-1}\cap u^\perp$. This normalized Funk transform is self-adjoint: both pairings can be written as an integral over a uniformly distributed ordered orthonormal pair, whose distribution is invariant under exchange.

Put $p=d/(d-1)$ and $q=d$, and associate to $K$ the positive $L^p$-unit function $$f=\frac{\rho_K^{\,d-1}}{\|\rho_K^{\,d-1}\|_p}.$$ Polar integration gives $\rho_{IK}=\kappa_{d-1}R(\rho_K^{\,d-1})$, where $\kappa_i=|B_i|$. Thus the function associated to $IK$ is $$Tf=\frac{(Rf)^{q-1}}{\|Rf\|_q^{q-1}}.$$ By Hölder’s inequality, $Tf$ is the unique maximizer of $\langle v,Rf\rangle$ over nonnegative $L^p$-unit functions $v$, and the maximum is $\|Rf\|_q$. Apply that same maximization at $Tf$, with $f$ as a competitor: $$\|R(Tf)\|_q
  =\langle T^2 f,R(Tf)\rangle
  \ge \langle f,R(Tf)\rangle
  =\langle Tf,Rf\rangle
  =\|Rf\|_q .$$ Equality holds exactly when $T^2f=f$; equality almost everywhere here is equality everywhere by continuity. In geometric terms, this is exactly $I^2K=cK$ for some $c>0$.

To see why this applies on the linear quotient, set $\mathcal L(K)=\|Rf\|_q$. Since $$|K|=\kappa_d\int_{S^{d-1}}\rho_K^d\,d\sigma,
  \qquad
  \mathcal L(K)^d
   = \frac{\kappa_d^{d-2}}{\kappa_{d-1}^d}
      \frac{|IK|}{|K|^{d-1}},$$ it suffices that the displayed volume ratio is invariant. The intersection body obeys $I(AK)=|\det A|A^{-T}(IK)$ (Fish et al. 2011, 2630). Indeed, the $(d-1)$-Jacobian of $A$ on the section hyperplane perpendicular to $A^Tu$ is $|\det A|/\|A^Tu\|_2$, giving this formula direction by direction. In particular $|I(AK)|=|\det A|^{d-1}|IK|$, as required.

If $I^mK=AK$, then $\mathcal L(I^mK)=\mathcal L(K)$. The intervening steps are monotone, so equality holds at the first step. It follows that $I^2K=cK$, and the 2025 theorem gives a centered ellipsoid. Conversely, covariance makes the ellipsoid class fixed. In dimension two every class is fixed, as the original paper notes; the question and theorem exclude it.

# Uniform attraction for convex bodies

Busemann’s theorem ensures that $I$ preserves the class of origin-symmetric convex bodies (Busemann 1949). Its Banach–Mazur quotient is compact by John normalization and Blaschke selection: each class has a representative between $B_d$ and $\sqrt d B_d$. On these representatives Hausdorff convergence implies uniform radial convergence, since the uniform inner radius turns small support-function errors into small multiplicative inclusions. The radial formula and linear covariance therefore make $I$ and $\mathcal L$ continuous on this quotient.

The continuous increment $\Delta(K)=\mathcal L(IK)-\mathcal L(K)$ is nonnegative and vanishes only at the ball class, by the equality condition and the two-iterate theorem. In particular, a maximum $M$ of $\mathcal L$ on the compact quotient is attained only there. For any neighborhood $U$ of the ball class with nonempty complement, choose $t$ strictly between $\max_{K\notin U}\mathcal L(K)$ and $M$. The compact sublevel $\{\mathcal L\le t\}$ has a positive minimum increment $\delta$ if it is nonempty. Every orbit must leave that sublevel within $1+\lfloor(M-\min\mathcal L)/\delta\rfloor$ steps, after which monotonicity keeps it in $\{\mathcal L>t\}\subset U$. This gives uniform convergence for fixed $d$, with no asserted numerical rate. The compactness argument is for convex bodies; the classification of periodic classes did not require convexity.

# AI Usage

OpenAI Dot developed the Hölder monotonicity argument and its affine and compactness consequences, checked the original question and later literature, and drafted the proof.

# AI Reviewers

An independent OpenAI reviewer checked the normalization, strict equality, affine covariance, all-period reduction, and the compact uniform convergence argument.





Busemann, Herbert. 1949. “A Theorem on Convex Bodies of the Brunn–Minkowski Type.” *Proceedings of the National Academy of Sciences* 35 (1): 27–31. <https://doi.org/10.1073/pnas.35.1.27>.





Fish, Alexander, Fedor Nazarov, Dmitry Ryabogin, and Artem Zvavitch. 2011. “The Unit Ball Is an Attractor of the Intersection Body Operator.” *Advances in Mathematics* 226 (3): 2629–42. <https://doi.org/10.1016/j.aim.2010.07.018>.





Milman, Emanuel, Shahar Shabelman, and Amir Yehudayoff. 2025. “Fixed and Periodic Points of the Intersection Body Operator.” *Inventiones Mathematicae* 241: 509–58. <https://doi.org/10.1007/s00222-025-01342-z>.





Spektor, S. 2026. “Quantitative Stability of the Intersection Body Operator Near the Ball, and the Dynamical Origin of the Two-Dimensional Degeneracy.” <https://arxiv.org/pdf/2607.09412#page=9>.




