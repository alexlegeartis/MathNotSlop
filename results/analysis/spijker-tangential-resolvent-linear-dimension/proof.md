::: slopquestion
If a closed set $W\subset\overline{\mathbb D}$ has finitely many unit-circle contacts, each of order at most $q\ge0$, and $\|(\zeta I-B)^{-1}\|\le L/d(\zeta,W)$ for every $\zeta\notin W$, must $\|B^n\|\le\gamma Ls^{q/(1+q)}$ for all $s\times s$ matrices and $n\ge1$?
:::

#### Setup.

Write $d(\zeta,W)=\inf_{w\in W}|\zeta-w|$. The contact assumption at $\eta\in W\cap\partial\mathbb D$ is $$1-|w|\ge c_1|w-\eta|^{1+q}\quad (w\in W,\ |w-\eta|\le c_0)$$ for positive constants $c_0,c_1$. The source allows any induced matrix norm, explicitly including the maximum norm. We use that norm. The known upper bounds in Theorems 1 and 2 of [@spijker1997], the second from [@spijkerstraetemans1996], give $$\|B^n\|\le C(W,q)L\min\{s,n^{q/(1+q)}\}.
 \tag{1}$$ Indeed the distance resolvent condition implies the ordinary Kreiss condition because $W\subset\overline{\mathbb D}$. In particular the $q=0$ case of the conjecture is already affirmative by the known time bound.

#### A fixed contact domain.

Fix any $q>0$, set $p=1+q$, and let $\theta_0=1/4$. Define $$W_q=\{re^{i\theta}:|\theta|\le\theta_0,\ 0\le r\le1-|\theta|^p\}.$$ It is compact, contains $0,1$, and has only the unit-circle contact $1$. For $w=re^{i\theta}\in W_q$, put $d=1-r$. Then $d\ge|\theta|^p$ and $$|w-1|^p\le(d+|\theta|)^p\le2^{p-1}(d^p+|\theta|^p)\le2^p d.$$ Along $r=1-|\theta|^p$ one has $|w-1|\sim|\theta|$, so no smaller contact order works. Thus $W_q$ has exact order $q$. For $0<\varepsilon\le\theta_0$ it contains the arc $$\Gamma_\varepsilon=\{(1-\varepsilon^p)e^{i\theta}:|\theta|\le\varepsilon\}.
 \tag{2}$$

#### A uniform resolvent bound.

Let $T_s$ have columns $e_1+\cdots+e_j$, $j=1,\ldots,s$, and put $M(d)=T_s\operatorname{diag}(d_1,\ldots,d_s)T_s^{-1}$. Since the components of $T_s^{-1}x$ are $x_j-x_{j+1}$ with $x_{s+1}=0$, direct summation gives $$\|M(d)\|_\infty=\max_i\Bigl(|d_i|+\sum_{j>i}|d_j-d_{j-1}|\Bigr).
 \tag{3}$$ This is the elementary summing-basis multiplier identity. Choose any ordered points $\lambda_j$ on $\Gamma_\varepsilon$ and set $B=M(\lambda)$. Its spectrum lies in $W_q$. For $\zeta\notin W_q$, write $d=\operatorname{dist}(\zeta,\Gamma_\varepsilon)>0$ and choose a nearest point $w_0$ on this arc. Ordered variation of $(\zeta-w)^{-1}$ and (3) give $$\|(\zeta I-B)^{-1}\|_\infty
 \le d^{-1}+\int_{\Gamma_\varepsilon}|\zeta-w|^{-2}\,|dw|.$$ For arclength distance $t$ from $w_0$, the chord satisfies $|w-w_0|\ge2t/\pi$ because the total angle is less than $\pi$. The triangle inequality and minimality of $d$ imply $|\zeta-w|\ge\max\{d,|w-w_0|/2\}$. Integrating on the two sides, $$\int_{\Gamma_\varepsilon}|\zeta-w|^{-2}\,|dw|
 \le2\int_0^\infty\min\{d^{-2},\pi^2/t^2\}\,dt=\frac{4\pi}{d}.$$ It follows, uniformly in the dimension, arc and eigenvalue spacing, that $$\|(\zeta I-B)^{-1}\|_\infty
 \le\frac{L_0}{d(\zeta,W_q)},\qquad L_0=1+4\pi.
 \tag{4}$$ Here $\Gamma_\varepsilon\subset W_q$ ensures the last inequality. Thus the original resolvent condition holds on the entire complement of the prescribed fixed set, not just outside the unit disk.

#### Linear dimension growth.

For large $s$ set $\varepsilon_s=s^{-2/q}$, $n_s=\lceil\pi s/\varepsilon_s\rceil$, and $$r_s=1-\varepsilon_s^p,\qquad
 \lambda_j=r_s\exp\!\left(\frac{i\pi(j-(s+1)/2)}{n_s}\right),
 \quad 1\le j\le s.$$ The angles have modulus at most $\varepsilon_s/2$, and the eigenvalues are distinct with modulus strictly smaller than $1$. At power $n_s$, adjacent eigenvalues have opposite phases and a common modulus $r_s^{n_s}$. By (3), $$\|B_s^{n_s}\|_\infty=(2s-1)r_s^{n_s}.$$ As $n_s\varepsilon_s^p\le\pi/s+\varepsilon_s^p\to0$, Bernoulli's inequality yields $r_s^{n_s}\to1$. Therefore $\|B_s^{n_s}\|_\infty\sim2s$, despite the fixed resolvent constant (4). This refutes the proposed dimension exponent $q/(1+q)$, and in fact every sublinear dimension-only bound at this fixed contact order. By (1), the sharp universal exponent in dimension is one for all $q>0$ (zero for $q=0$ by the known theorem). At $q=1$, the same arcs also lie in the ordinary tangent disk $D(1/2,1/2)$, because on rays its outer radius is $\cos\theta$ and $1-\varepsilon^2\le\cos\theta$ for $|\theta|\le\varepsilon$.

#### Sharp mixed time and dimension envelope.

Fix the same $W_q,L_0$, and put $\alpha=(p-1)/p$. Choose $c\in(0,1)$ small enough that $\pi c/2\le\theta_0$ and $(\pi c/2)^p\le1/4$. Given $n,s\ge1$ with $cn^\alpha\ge2$, let $$k=\min(s,\lfloor cn^\alpha\rfloor),\qquad
 \varepsilon=\frac{\pi k}{2n},\qquad r=1-\varepsilon^p.$$ Use the preceding $k$-dimensional construction with eigenangles $\pi(j-(k+1)/2)/n$. Now $\varepsilon\le\theta_0$ and $n\varepsilon^p\le1/4$, so $\|B^n\|_\infty=(2k-1)r^n\ge3k/4$. Pad this matrix by a zero block to dimension $s$. Because $0\in W_q$, the zero-block resolvent has norm $1/|\zeta|\le1/d(\zeta,W_q)$; the maximum norm of the direct-sum resolvent is the maximum of the block norms. Hence (4) is unchanged. For $n\ge1$ the power norm is unchanged too. If $cn^\alpha<2$, take $B=I_s$, which satisfies (4) since $1\in W_q$ and has power norm $1$. Thus, using $k\ge(c/2)\min(s,n^\alpha)$ in the first case, we have $$\sup_{B:\,\text{condition (5) with }W_q,L_0}\|B^n\|_\infty
 \asymp_q \min\{s,n^{q/(1+q)}\}.$$ The upper half is exactly (1); the lower holds uniformly for all positive integers $n,s$ with the same prescribed set and constant.

#### Related work and scope.

The original paper explicitly credits the sharp time exponent and an example with $n=s$ of growth $s^{q/(1+q)}$ to the 1996 study [@spijkerstraetemans1996]; neither gives a new dimension lower bound. We credit the classical summing-basis multiplier mechanism and use the explicit short-arc resolvent bound to obtain the larger dimension extremum. The distinct generalized resolvent conditions of [@borovykhspijker2000], and the unrestricted Kreiss-condition Euclidean-norm example of [@spijkertracognawelfert2003], do not impose the distance-to-fixed-contact-set hypothesis of this conjecture. The later sublinear-resolution result for unimodular spectra in uniformly convex spaces [@nikolski2014] has different hypotheses. The 1996 full paper, related 1997 dissertation and 1998 lecture notes could not be fully recovered in our priority search; the earliest exact wording verified is the 1997 conjecture. This addresses the original arbitrary-induced-norm setting and does not settle a Hilbert-norm-only refinement or iterated-resolvent versions. We make no absolute priority claim.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot independently located the exact source, developed the tangential short-arc construction and the all-parameter sharp lower bound, and prepared this proof. The literature and available public problem/proof catalogues were checked; their coverage is incomplete. No Lean formalization is claimed. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent mathematical review by the coordinating OpenAI Dot agent checked the source's exact conditions, the fixed contact domain, summing-basis identity, resolvent variation and chord estimates, alternating powers, Bernoulli lower bound, and zero-block/identity padding. All passed. This is AI review, not external peer review.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
