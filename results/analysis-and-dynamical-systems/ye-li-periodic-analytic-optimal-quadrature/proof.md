# Question and answer

Use normalized Lebesgue measure on $\mathbb T=\mathbb R/2\pi\mathbb Z$. Given $r,b>0$, set $\widehat G(k)=e^{-r|k|^b}$, and write $\mathcal A_p=\{G*\phi:\|\phi\|_p\le1\}$. In particular $\widehat G(0)=1$: constants in this unit ball are *bounded*. Let $I(f)$ denote the mean. Write $Q^*_m(f)=m^{-1}\sum_{j=0}^{m-1}f(2\pi j/m)$ and $$e_m(p)=\inf_Q E_p(Q),\qquad E_p(Q)=\sup_{f\in\mathcal A_p}|I(f)-Q(f)|,\quad
 Q(f)=\sum_{j=1}^m w_j f(t_j).$$ The nodes and real weights may be arbitrary. Theorem 5 of Ye and Li (Ye and Li 2011) gives $E_p(Q^*_m)\asymp e^{-rm^b}$. They conclude:

> We conjecture that the rectangle formula is optimal among all linear quadrature formulas.

Their next sentence identifies the missing step as a matching lower estimate.



**Theorem 1**. *There are positive constants $c,C$ depending only on $r,b$ such that, for every $m\ge1$ and $1\le p\le\infty$, $$c e^{-rm^b}\le e_m(p)\le E_p(Q^*_m)\le C e^{-rm^b}.$$*



The upper estimate follows by aliasing: $|\widehat\phi(k)|\le1$, so $E_p(Q_m^*)\le2\sum_{\ell\ge1}e^{-r(\ell m)^b}\le C e^{-rm^b}$. For the reverse inequality we exhibit, for any $m$ nodes, a real function in $\mathcal A_\infty\subseteq\mathcal A_p$ vanishing on them and having mean at least $c e^{-rm^b}$.

# Two nodal functions

Write $z_j=e^{it_j}$. If $b\ge1$, take the nonnegative trigonometric polynomial $P(t)=|\prod_j(e^{it}-z_j)|^2$ normalized to have mean one. Its Fourier coefficients are supported on $[-m,m]$ and each has modulus at most one. Removing the multiplier $\widehat G$ costs at most $1+2\sum_{k=1}^m e^{r k^b}\le C_r e^{rm^b}$ in $L^\infty$, since $m^b-k^b\ge m-k$. Division by this cost finishes the proof in this case.

Now suppose $0<b<1$. The tangent line to $rx^b$ at $m$ is $hx+d$, where $h=rbm^{b-1}$ and $d=r(1-b)m^b$. Put $R=e^h$ and let $$B(z)=\zeta\prod_{j=1}^m\frac{z/R-z_j/R}{1-\overline z_j z/R^2},
 \qquad |\zeta|=1,\quad B(0)=R^{-m}.$$ On $|z|=R$ this finite Blaschke product has modulus one. Its restriction $f(t)=B(e^{it})$ has the required zeros and mean $e^{-hm}$. Set $H(t)=B(Re^{it})$. Both $H$ and $f$ have only nonnegative frequencies, with $\widehat H(k)=e^{hk}\widehat f(k)$. Thus $f=G*\phi$ for $\phi=e^d U_m*H$, where $$U_m(t)=\sum_{k=0}^\infty e^{r k^b-hk-d}e^{ikt}.$$ The following bound gives $\|\phi\|_\infty\le C e^d$. Take real parts and divide by $Ce^d$. The mean is then $C^{-1}e^{-hm-d}=C^{-1}e^{-rm^b}$, proving Theorem <a href="#main" data-reference-type="ref" data-reference="main">1</a>.



**Lemma 1**. *For $0<b<1$ there is $C_{r,b}<\infty$ independent of $m$ such that $\|U_m\|_1\le C_{r,b}$.*





*Proof.* Put $w=m^{1-b/2}$ and $F(x)=r x^b-hx-d$. For $m/2\le x\le2m$, the relations $F(m)=F'(m)=0$ and $-F''(x)\asymp w^{-2}$ give $$F(x)\le-c(x-m)^2/w^2,\qquad |F'(x)|\le C|x-m|/w^2.$$ On $[0,m/2]$ one has $F(x)\le-cm^b$ by monotonicity. On $[2m,\infty)$ the tangent at $2m$ gives $F(x)\le-cm^b-c'h(x-2m)$. Write $u_k=e^{F(k)}$ for $k\ge0$ and $u_k=0$ otherwise. Summing the Gaussian center and the two tails gives $\sum_k u_k^2\le Cw$: the tails contribute at most $C(m+1+h^{-1})e^{-2cm^b}$. Also $\max|\Delta u_k|\le C/w$, using the derivative of $e^F$ in the center and the exponentially small values in the tails. A step crossing an endpoint of the central interval is bounded by the same estimates on its two parts; the jump at zero is $e^{-d}$. Since $(u_k)$ is unimodal with peak one, $\sum|\Delta u_k|\le2$, so $\sum|\Delta u_k|^2\le C/w$. By Cauchy–Schwarz with weight $1+w^2|1-e^{it}|^2$, followed by Parseval, $$\|U_m\|_1^2\le\frac{C}{w}
 \left(\sum_k u_k^2+w^2\sum_k|\Delta u_k|^2\right)\le C.$$ Here the integral of the reciprocal weight is $O(1/w)$ because $|1-e^{it}|\ge2|t|/\pi$ on $[-\pi,\pi]$. ◻



# The leading constant for $b>1$



**Theorem 2**. *For fixed $r>0$ and $b>1$, uniformly for $1\le p\le\infty$ and conjugate exponent $q$, $$e_m(p)\sim E_p(Q_m^*)\sim 2\|\cos\|_{L^q(\mathbb T)}\,e^{-rm^b}.$$*





*Proof.* By duality, $E_p(Q)=\|D\|_q$ where $D(t)=1-\sum_j w_j G(t-t_j)$. This norm formula also holds at both endpoints. For the rectangle rule the first nonconstant frequencies are $\pm m$ and the remaining coefficients have absolute sum $o(e^{-rm^b})$, giving its stated equivalent. To bound all competing rules from below it suffices to consider $E_p(Q)\le2 E_p(Q_m^*)$. Put $a_k=\sum_j w_j e^{-ikt_j}$. From $|\widehat D(k)|\le\|D\|_q$ we get $$|a_0-1|=O(e^{-rm^b}),\qquad |a_k|\le C e^{-r(m^b-k^b)}\quad(1\le k<m).$$ Their sum for $1\le k<m$ is $o(1)$: for $k\le m/2$ use exponential smallness and for $m/2< k<m$ use $m^b-k^b\ge c_b m^{b-1}(m-k)$.

The Hermitian Toeplitz matrix $(a_{i-j})_{i,j=0}^m$ has rank at most $m$, since it is a sum of $m$ rank-one matrices. Up to an error $o(1)$ in operator norm it equals the identity plus entries $a_m,\bar a_m$ in its opposite corners; bound the error by its largest absolute row sum. The latter matrix has eigenvalues $1,1\pm|a_m|$ (omitting the eigenvalue $1$ of multiplicity zero for $m=1$). Singularity of the Toeplitz matrix gives $|a_m|=1+o(1)$.

Signed weights may be large, so we must control higher moments. In the unit disk, $$\sum_{k\ge0}a_k z^k=\frac{P(z)}{\prod_{j=1}^m(1-e^{-it_j}z)},\qquad \deg P<m.$$ The denominator has coefficient $\ell^1$ norm at most $2^m$. As $a_0,\dots,a_{m-1}$ are bounded, each numerator coefficient has modulus at most $C2^m$. On $|z|=1/2$ the quotient has modulus at most $C4^m$. Cauchy’s estimate gives $|a_k|\le C4^m2^k$ for every $k$.

Average $D$ over the $m$ rotations $2\pi j/m$, then replace it by half its difference from its translate by $\pi/m$. Both operations contract $L^q$. They retain exactly the odd multiples of $m$. The tail at $|k|\ge3m$ has absolute sum $o(e^{-rm^b})$: for large $m$ and $k\ge3m$, $rk^b/2\ge k\log 2+m\log4$, and $\sum_{k\ge3m}e^{-rk^b/2}=o(e^{-rm^b})$. The two frequencies $\pm m$ give a phase-shifted cosine of amplitude $2|a_m|e^{-rm^b}$. All error terms are independent of $p$ and $\|\cos\|_q\ge\|\cos\|_1>0$. This proves the equivalence. ◻



# Rate is not exact finite-sample optimality

For $p=2$, Parseval gives $E_2(tQ_m^*)^2=(1-t)^2+t^2 A$, where $A=2\sum_{\ell\ge1}e^{-2r(\ell m)^b}>0$. Taking $t=(1+A)^{-1}$ strictly improves on the unscaled rectangle rule: its squared error falls from $A$ to $A/(1+A)$. This uses the bounded constant mode. Even if weights must be positive and sum to one, exact optimality at fixed $m$ fails in general. Take $p=2$, $m=2$, $b=4$, $r=(\log 2)/32$. The two nodes $0,\theta$, each with weight $1/2$, have squared worst-case error $\sum_{k\ge1}c_k(1+\cos(k\theta))$ with $c_k=e^{-2rk^4}=2^{-(k/2)^4}$. Change $\theta$ from $\pi$ to $2\pi/3$. The change from $k=1,2$ is $c_1/2-3c_2/2<1/2-3/4=-1/4$. The absolute contribution of all $k\ge3$ is at most $2\sum_{k\ge3}2^{-k-2}=1/8$, since $(k/2)^4\ge k+2$ there. Thus the nonequidistant rule has smaller error. We do not classify finite-sample minimizers.

# Related Work

Ye and Li (Ye and Li 2011) established the error order for the equispaced rule itself. Earlier optimal rectangle formulas for variation-diminishing convolution classes, including Poisson-type kernels, were obtained by Nguyên (Nguyên 1987); our proof does not assume variation diminution. Exponential convergence and tractability of multivariate Hilbert-space integration in related Korobov spaces were studied in (Dick et al. 2011). The present estimate concerns the unrestricted one-dimensional minimax error with the same $r$ in the exponent, throughout the source range $1\le p\le\infty$.

# AI Usage

OpenAI Dot developed the nodal constructions, the multiplier estimate and the Toeplitz argument, and checked the analytic class and the original question against the published article.

# AI Reviewers

An independent OpenAI Dot review checked the source question, the Blaschke lower bound and multiplier norm, the Toeplitz rank and Fourier tail argument for the sharp constant, and the two-node counterexample. No human or proof-assistant verification is claimed.





Dick, Josef, Gerhard Larcher, Friedrich Pillichshammer, and Henryk Woźniakowski. 2011. “Exponential Convergence and Tractability of Multivariate Integration for Korobov Spaces.” *Mathematics of Computation* 80: 905–30. <https://www.dmg.tuwien.ac.at/nfn/expo.pdf>.





Nguyên, Thi Thiêu Hoa. 1987. “Best Quadrature Formulas and Methods of Reconstructing Functions Defined by Variation Diminishing Kernels.” *Mathematics of the USSR-Sbornik* 58 (1): 101–17. <https://www.mathnet.ru/eng/sm1852>.





Ye, Peixin, and Xuehua Li. 2011. “Optimal Approximation of Function and Integration on Some Analytic Classes.” *Information Technology Journal* 10 (11): 2196–2201. <https://doi.org/10.3923/itj.2011.2196.2201>.




