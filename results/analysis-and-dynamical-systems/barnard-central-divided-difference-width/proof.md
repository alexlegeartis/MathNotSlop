# The conjecture

For a polynomial $p$ and $\lambda>0$, set 

$$
\delta_\lambda(p)(z)=\frac{p(z+\lambda)-p(z-\lambda)}{2\lambda},
 \qquad
 W[p]=\max_{p(z)=0}\Re z-\min_{p(z)=0}\Re z.
$$

 [Barnard, 1990](https://doi.org/10.1007/BFb0087893) (Section 2, Conjecture 5, p. 5) asks whether $W[\delta_\lambda(p)]$ decreases monotonically to zero for $\lambda>W[p']$. His Conjecture 4 had proposed monotonicity for all $\lambda$ and was already refuted below the revised threshold. The cited Barnard--Evans--FitzGerald preprint established the dyadic monotonicity and upper bound in the survey; its full text was not located. We address only the revised Conjecture 5.

**Theorem 1**. For every $M>0$ there is a real polynomial $p$ of degree eight and $\lambda_2>\lambda_1>M W[p']$ with $W[\delta_{\lambda_2}(p)]>W[\delta_{\lambda_1}(p)]$. For every fixed polynomial of degree at least two, the width is nevertheless eventually nonincreasing.

# Perturbation of simple imaginary roots

Let $a=1+\sqrt2$, $b=\sqrt2-1$ and define $p_\varepsilon$ by 

$$
p_\varepsilon'(z)=z^7+\varepsilon R(z),\quad
 R(z)=-2z^6+(2+4\sqrt2)z^4-(4+4\sqrt2)z^2
       +\frac{128}{105}+\frac{8\sqrt2}{15}.
$$

 An arbitrary additive constant in $p_\varepsilon$ is immaterial. Write 

$$
A_\lambda f(z)=\frac1{2\lambda}\int_{-\lambda}^\lambda f(z+t)\,dt .
$$

 Then $\delta_\lambda(p_\varepsilon)=Q_\lambda+\varepsilon A_\lambda R$, where 

$$
Q_\lambda=A_\lambda z^7
 =z^7+7\lambda^2z^5+7\lambda^4z^3+\lambda^6z
 =z(z^2+\lambda^2)(z^2+a^2\lambda^2)(z^2+b^2\lambda^2).
$$

 Its roots $i\lambda x$ for $x\in\{0,\pm1,\pm a,\pm b\}$ are simple when $\lambda>0$. By analytic root perturbation the roots of the perturbed polynomial are 

$$
z_x(\lambda,\varepsilon)=i\lambda x+\varepsilon w_x(\lambda)
   +O(\varepsilon^2),\qquad
 w_x(\lambda)=-\frac{A_\lambda R(i\lambda x)}{Q_\lambda'(i\lambda x)}.
$$

 The displacements are real since $R$ and $Q_\lambda'$ are even with real coefficients. At $\lambda=1$ the explicit identity 

$$
A_1R(z)=-\frac{2zQ_1(z)}{z^2+a^2}
$$

 implies $w_{\pm a}(1)=1$ (using the limiting quotient at the corresponding simple roots) and all other $w_x(1)=0$. Thus $W[\delta_1(p_\varepsilon)]=\varepsilon+O(\varepsilon^2)$ for positive $\varepsilon$.

To compare nearby widths, write $R(z)=\sum_{j=0}^3r_{2j}z^{2j}$, $u=x^2$, and 

$$
\begin{aligned}
 S_0(u)&=1,& S_2(u)&=1/3-u,\\
 S_4(u)&=1/5-2u+u^2,& S_6(u)&=1/7-3u+5u^2-u^3,\\
 D(u)&=1-21u+35u^2-7u^3.
\end{aligned}
$$

 Direct integration gives $A_\lambda R(i\lambda x)=\sum_j r_{2j}\lambda^{2j}S_{2j}(u)$ and $Q_\lambda'(i\lambda x)=\lambda^6D(u)$. Consequently 

$$
w_x'(1)=\frac{6r_0+4r_2S_2(u)+2r_4S_4(u)}{D(u)} .
$$

 At $u=a^2,b^2$ respectively this yields 

$$
w_a'(1)=-\frac{247}{105}+\frac{2\sqrt2}{5},\qquad
 w_b'(1)=-\frac{31}{35}-\frac{16\sqrt2}{15}.
$$

 Their difference is $22(\sqrt2-1)/15>0$. Fix $\lambda_2>1$ sufficiently close to one so that $w_a(\lambda_2)-w_b(\lambda_2)>1$. Then for all sufficiently small positive $\varepsilon$, 

$$
W[\delta_{\lambda_2}(p_\varepsilon)]
 \ge \Re(z_a-z_b)>\varepsilon+O(\varepsilon^2)
 =W[\delta_1(p_\varepsilon)],
$$

 where the inequality follows from the strict fixed first-order gap. Meanwhile $p_\varepsilon'\to z^7$ coefficientwise, so all its roots tend to zero; hence $W[p_\varepsilon']\to0$. For any prescribed $M$, choose $\varepsilon$ small enough to have $M W[p_\varepsilon']<1$. This refutes the proposed monotonicity even above any uniform fixed multiple of the derivative width.

# Eventual monotonicity for a fixed polynomial

For a fixed $p$ of degree $d\ge2$ and leading coefficient $c$, set $\tau=1/\lambda$. The polynomial $\lambda^{-(d-1)}\delta_\lambda(p)(\lambda z)$ is analytic in $\tau$ at zero and has limit $c((z+1)^d-(z-1)^d)/2$. Its $d-1$ roots are distinct and purely imaginary, as follows by solving $(z+1)/(z-1)=e^{2\pi i j/d}$ for $1\le j<d$. The implicit function theorem produces analytic root branches $z_j(\tau)$ near zero. The real parts of actual roots $\tau^{-1}z_j(\tau)$ extend real-analytically at zero because $\Re z_j(0)=0$.

Differences of these finitely many real-analytic functions have a fixed sign for sufficiently small positive $\tau$, unless identically zero. Thus the maximum and minimum are eventually attained by fixed branches and $W$ is real-analytic in $\tau$. The width tends to zero by the $O(1/\lambda)$ result recorded in [Barnard, 1990](https://doi.org/10.1007/BFb0087893) (p. 4); alternatively the next coefficient of $p$ can be removed by translation, after which the first correction in each scaled root is $O(\tau^2)$. Therefore $W$ is either identically zero near $\tau=0$ or has expansion $c_0\tau^k+O(\tau^{k+1})$ with $c_0>0$ and integer $k\ge1$. It is increasing for small positive $\tau$, hence decreases with $\lambda$ for all sufficiently large $\lambda$. The threshold necessarily depends on more than a fixed multiple of $W[p']$.

# AI Usage

OpenAI Dot developed the explicit perturbation and asymptotic argument, and checked the primary problem and related literature.

# AI Reviewers

An independent OpenAI Dot review verified the exact polynomial identities and derivatives in $\mathbb Q(\sqrt2)$, the simple-root argument, and the eventual-monotonicity statement. No external peer review or formal kernel verification is claimed.
