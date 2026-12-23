# Question

For $p,q>1$ with $1/p+1/q>1$, put $\lambda=1/p'+1/q'=2-1/p-1/q\in(0,1)$, where primes denote conjugates. Let $K\ge0$, not identically zero almost everywhere, be homogeneous of degree $-s$, $s>0$. Write $k(\alpha)=\int_0^\infty K(1,z)z^{-\alpha}\,dz$, finite for $1-s<\alpha<1$. Take $A_1\in((1-s)/p',1/p')$, $A_2\in((1-s)/q',1/q')$. Perić and Vuković (Perić and Vuković 2009, 536) asked:

> *It remains an open problem if the constant $L=k(q'A_2)^\lambda$ is the best possible one under condition $p'A_1+q'A_2=2-s$, even if the kernel is $K(x,y)=(x+y)^{-s}$?*

The question concerns their inequality (28), equivalently (29): $$\int_0^\infty\!\!\int_0^\infty K(x,y)^\lambda f(x)g(y)\,dx\,dy
 \le L\|x^{(1-s)/q'+A_1-A_2}f\|_{L^p(dx)}
        \|y^{(1-s)/p'+A_2-A_1}g\|_{L^q(dy)} .$$ They trace the non-conjugate problem to Bonsall (Bonsall 1951). We answer the explicit 2009 question, not the numerical determination of the best constant for each fixed kernel.

# Proof via reduction

Set $r=1/\lambda$ and $C_t=(t^{1/t}/(t')^{1/t'})^{1/2}$.



**Theorem 1**. *Under the question’s condition on $A_1,A_2$, the actual optimal constant $B(K)$ satisfies $$B(K)\le C_pC_qC_r L<L .$$ The factor $C_pC_qC_r$ is optimal over homogeneous kernels, even symmetric kernels. For a fixed kernel equality in the first inequality holds exactly when $$t\longmapsto [K(1,e^t)e^{(1-q'A_2)t}]^\lambda$$ is a nonzero Gaussian almost everywhere.*





*Reduction and strict universal improvement.* Put $a_x=1/p+(1-s)/q'+A_1-A_2$ and $a_y=1/q+(1-s)/p'+A_2-A_1$. For $x=e^u,\ y=e^v$, set $F(u)=e^{a_xu}f(e^u)$, $G(v)=e^{a_yv}g(e^v)$. Their ordinary $L^p,L^q$ norms equal the two weighted norms, and these transformations are onto. Homogeneity and $a_x+a_y=2-s\lambda$ give the trilinear integral $$\iint_{\mathbb R^2}F(u)G(v)h(v-u)\,du\,dv,\qquad
 h(t)=K(1,e^t)^\lambda e^{(1-a_y)t}.$$ The imposed parameter relation gives $1-a_y=\lambda(1-q'A_2)$; consequently $\|h\|_r=k(q'A_2)^\lambda=L$. As $1/p+1/q+1/r=2$, sharp Young (Beckner 1975; Brascamp and Lieb 1976) gives the first upper bound.

For strictness write $a=1/p'$, $b=1/q'$, $c=1/r'$, all positive with sum one. Since $a<(1-b)(1-c)$ and cyclically, multiplying the logarithms by their corresponding weights gives $$\sum_{z\in\{a,b,c\}}z\log z
 <\sum_{z\in\{a,b,c\}}(1-z)\log(1-z).$$ Their difference is $\log(C_p C_q C_r)^2$; hence the factor is strictly below one. ◻



# Attainment for each fixed kernel

Here is why an optimal constant cannot approach the sharp Young bound without an actual maximizing pair. Let $T F=h*F$ (reflection of the kernel if needed), $B=\|T:L^p\to L^{q'}\|>0$. Since $q'>p$, a nonnegative maximizing sequence $F_n$ of norm one is nonvanishing after translation. Indeed take smooth compact $h_0$ approximating $h$ sufficiently well in $L^r$. Young gives $\|h_0*F_n\|_{q'}\ge B/2$ eventually, whereas $\|h_0*F_n\|_p\le\|h_0\|_1$. Interpolation with $L^\infty$ gives a positive lower bound on $\|h_0*F_n\|_\infty$. Translate each $F_n$ to put such a value at zero. Pass to a weak $L^p$ limit $F$; pairing with the reflected $h_0$ shows $F\ne0$.

Convolution by $h$ takes weak convergence of bounded $L^p$ sequences to strong local $L^{q'}$ convergence. For a smooth compact kernel this follows by uniform local equicontinuity, boundedness and pointwise convergence from weak convergence. For $h\in L^r$ approximate in $L^r$ and bound the error by Young. The same holds for $T^*:L^q\to L^{p'}$. In particular $TF_n\to TF$ almost everywhere on a subsequence.

To obtain pointwise convergence of the inputs, choose the norming dual functions $G_n=(TF_n/\|TF_n\|_{q'})^{q'-1}$, of $L^q$ norm one. Then $V_n=T^*G_n$ satisfies $\|V_n\|_{p'}\to B$ and $\int F_n V_n\to B$. The functions $U_n=(V_n/\|V_n\|_{p'})^{p'-1}$ also have unit $L^p$ norm and extremize the pairing with $V_n/\|V_n\|_{p'}$. The norm of $(U_n+F_n)/2$ tends to one, so uniform convexity gives $\|F_n-U_n\|_p\to0$. Select a weak limit of $G_n$; local compactness of $T^*$ gives almost-everywhere convergence of $V_n$, then of $U_n$, after passage to subsequences. The $L^p$ difference gives almost-everywhere convergence of $F_n$ on a further subsequence. Its pointwise limit equals $F$, by boundedness in $L^p$ and uniqueness of the weak limit.

Let $t=\|F\|_p^p\in(0,1]$. The Brezis–Lieb lemma (Brezis and Lieb 1983) on input and output, followed by the operator bound on the difference, gives $$B^{q'}\le B^{q'}\big[t^{q'/p}+(1-t)^{q'/p}\big].$$ The exponent $q'/p>1$ excludes $t\in(0,1)$; thus $t=1$, $F_n\to F$ in $L^p$, and $F$ attains $B$. Norming the output gives a maximizing trilinear pair.

# Optimality over kernels

The equality theorem for sharp Young in strictly interior exponents identifies all nonnegative extremizers as compatible Gaussians (Brascamp and Lieb 1976; Lieb 1990). By attainment, if $B(K)=C_p C_q C_r L$, then $h$ must be Gaussian. Conversely, for any Gaussian $h$ one can choose compatible Gaussian $F,G$ and attain this bound. Such transformed kernels are admissible: for $a>0$, take $$K(x,y)=(xy)^{-s/2}
 \exp\big[-(a/\lambda)(\log(y/x))^2\big].$$ It is homogeneous, symmetric, and all required moments are finite. Its transformed kernel is Gaussian, possibly with nonzero center. For the specific kernel $K(x,y)=(x+y)^{-s}$, the second derivative of $\log h(t)$ is $-s\lambda e^t/(1+e^t)^2$, not constant, so even the improved universal bound is strict.

The conjugate endpoint $\lambda=1$ is different: ordinary Young with $h\in L^1$ has sharp bound $\|h\|_1$, approached by normalized indicators of the same increasingly long interval. This is the known conjugate case.

# AI Usage

OpenAI Dot developed the logarithmic reduction and the fixed-kernel attainment and equality arguments, and drafted the note. The sharp Young theorem is a classical input.

# AI Reviewers

A separate OpenAI Dot review checked the exact original weighted norms and parameters, the strict factor, local compactness, nonvanishing and splitting argument, and Gaussian equality criterion. No human or proof-assistant verification is claimed.





Beckner, William. 1975. “Inequalities in Fourier Analysis.” *Ann. Of Math.* 102: 159–82.





Bonsall, F. F. 1951. “Inequalities with Non-Conjugate Parameters.” *Quarterly Journal of Mathematics* 2: 135–50. <https://doi.org/10.1093/qmath/2.1.135>.





Brascamp, Herm Jan, and Elliott H. Lieb. 1976. “Best Constants in Young’s Inequality, Its Converse, and Its Generalization to More Than Three Functions.” *Advances in Mathematics* 20 (2): 151–73. <https://doi.org/10.1016/0001-8708(76)90184-5>.





Brezis, Haïm, and Elliott H. Lieb. 1983. “A Relation Between Pointwise Convergence of Functions and Convergence of Functionals.” *Proceedings of the American Mathematical Society* 88: 486–90.





Lieb, Elliott H. 1990. “Gaussian Kernels Have Only Gaussian Maximizers.” *Inventiones Mathematicae* 102: 179–208.





Perić, Ivan, and Predrag Vuković. 2009. “Hardy–Hilbert’s Inequality with General Homogeneous Kernel.” *Mathematical Inequalities & Applications* 12 (3): 525–36. <https://files.ele-math.com/articles/mia-12-41.pdf>.




