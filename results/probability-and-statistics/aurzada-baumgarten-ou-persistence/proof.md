# Original question

For standard Brownian motion $B$, set $$\lambda_t=-\lim_{n\to\infty}\frac1n
 \log\mathbb P\bigl(B(e^{jt})\le0,\ j=0,\ldots,n\bigr).$$ The continuous-monitoring counterpart is $t/2$. Aurzada and Baumgarten (Aurzada and Baumgarten 2011) proved the strict inequality for sufficiently large $t$ and asked whether it holds for all $t>0$, and whether $\lambda_t\sim t/2$ as $t\downarrow0$.

> Does $\lambda_t<t/2$ hold also at small spacings, and does $\lambda_t\sim t/2$ as $t\downarrow0$? *[Aurzada and Baumgarten, Remark 10 (2011 preprint)](https://arxiv.org/pdf/1101.4857v1#page=13); [Remark 2.8, p. 246 (2011 journal)](https://alea.impa.br/articles/v8/08-13.pdf#page=12).*



**Theorem 1**. *The function $\lambda_t$ is strictly increasing and strictly concave, with $0<\lambda_t<t/2$ for every $t>0$. In particular, $\lambda_t/t$ is strictly decreasing. At zero, $$\lambda_t=\frac t2+\frac{\zeta(1/2)}{2\pi}\,t^{3/2}
       +O(t^{7/4}).$$*



# The compressed semigroup

The stationary Ornstein–Uhlenbeck process $U_s=e^{-s/2}B(e^s)$ has standard Gaussian law $\gamma$, generator $L=(\partial_x^2-x\partial_x)/2$, and transition $P_tf(x)=\mathbb E f(ax+\sigma Z)$, where $Z$ is standard normal, $a=e^{-t/2}$, and $\sigma^2=1-a^2$. By symmetry we use positive signs. Write $\mathcal H$ for $L^2((0,\infty),\gamma)$ and $K_t$ for the compression of $P_t$ to $\mathcal H$ by zero extension. The Hermite basis diagonalizes $P_t$, with eigenvalues $a^j$, $j\ge0$. Thus $K_t$ is compact, self-adjoint, and positive semidefinite. Its strictly positive kernel gives a positive unit top eigenfunction $v_t$: taking absolute values does not lower the Rayleigh quotient, and the eigen-equation gives positivity. Write $r_t$ for its eigenvalue; $0<r_t<1$, since a unit vector whose full-semigroup quotient is 1 would be constant on the entire line. The survival probability is $\langle 1,K_t^n1\rangle$, bounded between $r_t^n\langle 1,v_t\rangle^2$ and $r_t^n/2$. Hence $\lambda_t=-\log r_t$.

For every unit vector $f$ supported on the positive half-line, $\langle f,P_tf\rangle=\sum_{j\ge0}|c_j|^2 e^{-jt/2}$, where $c_j$ are its Hermite coefficients. No nonzero Hermite polynomial is supported on that half-line, so at least two coefficients occur. The sum is strictly log-convex by strict Hölder and is strictly decreasing. At an interior interpolation point choose its maximizing vector and apply its strict log-convexity, bounding both endpoint quotients by the top values. This proves strict concavity of $\lambda_t$, including the endpoint $\lambda_0=0$. To prove strict increase, take the maximizing vector at the larger time and compare its two quotients. Finally the trial function $x$ on the positive half-line satisfies $K_t x>a x$: the removed negative Gaussian tail has negative first moment. Its Rayleigh quotient shows $r_t>a$.

# The boundary profile

Let $G(u)$ be the mean overshoot of level $u\ge0$ by the zero-mean unit Gaussian random walk. The walk crosses almost surely. Conditional on the pre-crossing position and the crossing, the overshoot has density proportional to $\phi(y+b)$ on $y>0$, with $b\ge0$, where $\phi$ is the standard Gaussian density. Its decreasing likelihood ratio relative to the half-normal gives uniform Gaussian tails, also after mixing the conditional laws. By symmetry, conditioning on the first step of a walk started at $u$ and killed on the negative half-line gives $$H(u):=u+G(u)=\mathbb E[H(u+Z)\mathbf 1_{\{u+Z>0\}}].
 \tag{1}$$ Indeed, when that step exits, its overshoot is $-(u+Z)$; the remaining term follows by $\mathbb E(u+Z)=u$.

Let $A$ be the first strict ascending ladder height. It has a density and exponential moments by the preceding crossing description. Successive recorded heights are the renewal sums of independent copies of $A$. Write $$\rho=\frac{\mathbb EA^2}{2\mathbb EA}
      =-\frac{\zeta(1/2)}{\sqrt{2\pi}},\qquad h(u)=G(u)-\rho .$$ The zeta identification is the Gaussian ladder-height identity (Chang and Peres 1997, Theorem 1.1 and (3), pp. 789–790). We use the bound $|h(u)|+|h'(u)|\le Ce^{-cu}$. Here is a short verification of the decay needed below.

Let $\nu$ be the law of $A$, $k(u)=\mathbb E(A-u)_+$, and use hats for Laplace transforms. The renewal equation $G=k+\nu*G$ gives $\widehat G=\widehat k/(1-\widehat\nu)$ in the right half-plane. The denominator has no zero on the imaginary axis except a simple zero at 0, by absolute continuity. It stays bounded away from zero at large imaginary parts in a strip about the axis, by the uniform Riemann–Lebesgue lemma for exponentially weighted densities. By compactness the strip can be narrowed to exclude all other zeros. The residue at 0 is $\widehat k(0)/\mathbb EA=\rho$. Thus $R(z)=\widehat k(z)/(1-\widehat\nu(z))-\rho/z$ is analytic in the strip and $O((1+|\operatorname{Im}z|)^{-1})$ there, using integration by parts on $k$ for the latter. Shift Fourier inversion against a smooth compactly supported test function to the negative line $\operatorname{Re}z=-c$ in the strip. Its transformed test decays rapidly, so the horizontal integrals vanish. Plancherel on that line proves $e^{cu}h(u)\in L^2(0,\infty)$. Now (1) gives $$h(u)=\int_0^\infty \phi(y-u)h(y)\,dy
         -\int_{-\infty}^0\phi(y-u)(y+\rho)\,dy.$$ Weighted Cauchy–Schwarz gives exponential decay for the first integral and its derivative, and the second has Gaussian decay. This proves the claimed bound.

# Matching and the principal eigenvalue

Set $\kappa=(2\pi)^{-1/2}$. On $x>0$ choose $g=xw$ with $$w'(x)=-2\kappa e^{x^2/2}x^{-2}
             \int_x^\infty y^2e^{-y^2/2}\,dy .$$ Then $(L+\tfrac12)g=\kappa x$. Near zero, $w'=-x^{-2}-1/2+O(x)$; the integration constant is chosen so that $g(0)=1$, $g'(0)=0$, and $g''(0)=-1$. Extend $g$ by $1-x^2/2$ at $x\le0$. This is $C^2$; $g$ and the derivatives used below have at most polynomial growth (in particular $w'=O(1/x)$ at infinity). On the whole line, $$(L+\tfrac12)g=\kappa x+q(x),
 \qquad q(x)=(x^2/4-\kappa x)\mathbf1_{\{x<0\}}.$$ Variation of constants for $P_t$ gives $$P_tg-ag=\kappa atx+\int_0^t e^{-(t-s)/2}P_s q\,ds .
 \tag{2}$$ For $x\ge0$, $0<s\le1$, and $j=1,2$, the Gaussian transition gives $\mathbb E_x[|U_s|^j\mathbf1_{\{U_s<0\}}]
 \le C_j s^{j/2}e^{-c x^2/s}$. This follows by bounding the overshoot by $\sqrt{s}|Z|$ on the event $Z<-c'x/\sqrt{s}$. Its $\mathcal H$-norm is $O(s^{j/2+1/4})$. Thus the remainder in (2), restricted to the positive half-line, is $O(t^{7/4})$ in $\mathcal H$.

For $u=x/\sigma$ use the matched function $$f_t(x)=\sigma H(u)+\sigma\rho(g(x)-1)
       =x+\sigma\rho g(x)+\sigma h(u).$$ It differs from $x$ by $O(\sigma)$ in $\mathcal H$. Since $K_t[\sigma H(\cdot/\sigma)](x)=\sigma H(au)$ by (1), with $Y=ax+\sigma Z$ we have exactly $$\begin{aligned}
 K_tf_t-af_t
  ={}&\sigma\rho(P_tg-ag)+\sigma[h(au)-ah(u)]\\
     &-\sigma\rho\,\mathbb E[(g(Y)-1)\mathbf1_{\{Y<0\}}].
\end{aligned}$$ The middle term has norm $O(\sigma t\sqrt{\sigma})$: its pointwise absolute value is bounded by $C\sigma t(1+u)e^{-c'u}$. The last term has norm $O(\sigma t^{5/4})$ by the $j=2$ Gaussian bound. Using (2), we obtain $$K_tf_t-af_t=\sigma\rho\kappa at x+O_{\mathcal H}(t^{7/4}).
 \tag{3}$$

To extract the top eigenvalue from (3), the overlap $\langle v_t,x\rangle$ stays bounded away from zero as $t\downarrow0$. Indeed, zero-extending $v_t$ and expanding in Hermites, its squared coefficient tail over $j\ge M$ is at most $$\frac{1-r_t}{1-a^M}\le\frac{1-a}{1-a^M}\longrightarrow\frac1M .$$ This makes every sequence with $t\to0$ precompact in $\mathcal H$. Every limit is a nonnegative unit vector and has positive overlap with $x$, proving the claim by contradiction. Pair (3) with $v_t$ and divide by $\langle v_t,f_t\rangle=\langle v_t,x\rangle+O(\sigma)$. Self-adjointness gives $r_t-a=\sigma\rho\kappa at+O(t^{7/4})$. Taking the negative logarithm proves the theorem.

# Related work

Ehrhardt, Bray, and Majumdar (Ehrhardt, Bray, and Majumdar 2002, secs. II–III) studied the same sampled Gaussian kernel and used an independent-interval approximation to predict a square-root correction for the exponent per unit time. The unquantified dense-sampling limit follows from the later general continuity results of Aurzada and Mukherjee (Aurzada and Mukherjee 2023, Remark 3.8). The overshoot constant and its connection to barrier corrections are classical (Chang and Peres 1997); the calculation here gives its exact coefficient in the long-time eigenvalue and a controlled remainder.

# AI Usage

OpenAI Dot developed the matched Gaussian-walk and Ornstein–Uhlenbeck test function, its spectral error estimate, and the strict concavity argument. It checked the original problem and compared it with known sampling and overshoot results.

# AI Reviewers

An independent OpenAI research agent checked the original statements, the overshoot identity and shifted renewal transform, the matching cancellation and error bounds, and the spectral extraction and exact coefficient.





Aurzada, Frank, and Christoph Baumgarten. 2011. “Survival Probabilities of Weighted Random Walks.” *ALEA, Latin American Journal of Probability and Mathematical Statistics* 8: 235–58. <https://alea.impa.br/articles/v8/08-13.pdf>.





Aurzada, Frank, and Sumit Mukherjee. 2023. “Persistence Probabilities of Weighted Sums of Stationary Gaussian Sequences.” *Stochastic Processes and Their Applications* 159: 286–319. <https://sites.stat.columbia.edu/sumitm/SPA.pdf>.





Chang, Joseph T., and Yuval Peres. 1997. “Ladder Heights, Gaussian Random Walks and the Riemann Zeta Function.” *Annals of Probability* 25 (2): 787–802. <https://doi.org/10.1214/aop/1024404419>.





Ehrhardt, George C. M., Alan J. Bray, and Satya N. Majumdar. 2002. “Persistence of a Continuous Stochastic Process with Discrete-Time Sampling: Non-Markov Processes.” *Physical Review E* 65: 041102. <https://doi.org/10.1103/PhysRevE.65.041102>.




