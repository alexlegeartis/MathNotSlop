# The question and the answer

Let $m\ge2$ points be independent and uniform in a convex body $K\subset\mathbb R^d$ with nonempty interior. Denote by $p_m(K)$ the probability that their smallest enclosing Euclidean ball is contained in $K$. Bauer and Schneider (Bauer and Schneider 1995) identified the maximizers: they are the balls. About the value of the maximum Schneider (Schneider 2004, sec. 12.2.1) writes:

> *The value of this maximum is $n/(2n-1)$ if $d=2$, but is unknown for $d>2$.*

Here $n$ denotes the sample size, which we call $m$. The two-point case in every dimension was also known (Schneider and Weil 2008, after (8.62)). The smallest enclosing ball should not be confused with the sphere through a given set of points.



**Theorem 1**. *Write $B^d$ for the unit ball and $[z^j]$ for coefficient extraction. Define $$c_d=\frac{\sqrt\pi\,\Gamma(1+d/2)}{\Gamma((d+1)/2)},\qquad
 G_d(z)=\sum_{a=0}^d \binom{(d-1)/2}{a/2}z^a,$$ where the generalized binomial is defined by the gamma function. Then $$\boxed{\displaystyle
 \max_K p_m(K)=p_m(B^d)=
 \frac{m[z^d]\,G'_d(z)(1+c_dzG_d(z))^{m-1}}
      {d(m-1)\binom{dm}{d}}.}$$*



Only terms up to degree $d$ need to be retained in the polynomial product, regardless of $m$. For example, in dimension three the answer is $$\frac{24\binom m2+(54+27\pi^2/8)\binom m3+
         (27\pi^2/4)\binom m4}{3(m-1)\binom{3m}{3}}.$$

# The geometric reduction

Set $\sigma_j=2\pi^{j/2}/\Gamma(j/2)$, $\kappa_j=\sigma_j/j$, $b_{dq}=\prod_{j=1}^q \sigma_{d-j+1}/\sigma_j$ and $L=d(m-1)$. For independent uniform $U_0,\dots,U_q\in S^{q-1}$, let $$D=q!\,\operatorname{vol}_q(\operatorname{conv}\{U_0,\ldots,U_q\}),\qquad
 H(q,s)=\mathbb E[D^s\mathbf 1_{\{0\in\operatorname{conv}\{U_0,\ldots,U_q\}\}}].$$ The support-point calculation of Bauer and Schneider, in the normalization of (Schneider and Weil 2008, 369–71), gives $$\label{old}
 p_m(B^d)=\frac{1}{L\binom{dm}{d}}
 \sum_{q=1}^{\min(d,m-1)}\binom{m}{q+1}
 \frac{b_{dq}\sigma_q^{q+1}}{\kappa_d^q}H(q,d-q+1).$$ For clarity, $q+1$ counts the boundary points that determine the smallest ball. Their unit directions surround its center in their affine hull. After choosing these points, the others contribute $(\kappa_dr^d)^{m-q-1}$ for radius $r$. The affine and spherical Blaschke–Petkantschin formulas on the boundary points supply the moment $H$ and, after including the interior points, the radial factor $r^{L-1}\,dr$. For a ball with center $x$ to be contained in $B^d$ one needs $r\le1-\|x\|$; integrating first $r$ and then $x$ uses $\int_{B^d}(1-\|x\|)^L\,dx=\kappa_d/\binom{dm}{d}$. Formula <a href="#old" data-reference-type="eqref" data-reference="old">[old]</a> is the published reduction, not yet an evaluation.

# The angular moment

Set $U=(U_0,\ldots,U_q)$ and $D_i=|\det U_{\widehat i}|$, where the subscript means the $i$th column is omitted. Conditional on the unoriented columns, the signs of the columns are independent and fair. Their signed cofactor vector spans the null line; every coordinate is nonzero almost surely. Exactly two of the $2^{q+1}$ column signings make the dependence positive up to a common sign. For those two, the simplex contains the origin and splits into cones of volumes $D_i/q!$. Thus, including the case $q=1$, $$\label{sign}
 H(q,s)=2^{-q}\mathbb E(D_0+\cdots+D_q)^s .$$ This reflection argument is also used for spherical volume moments in (Edelsbrunner, Nikitenko, and Reitzner 2017, sec. 4).



**Lemma 1**. *For $a_i\ge0$, $s=\sum_{i=0}^q a_i$, $$\mathbb E\prod_{i=0}^q D_i^{a_i}
 = B(q,s)\prod_{i=0}^q
 \frac{\Gamma((1+a_i)/2)\Gamma(q/2)}
      {\sqrt\pi\,\Gamma((q+s-a_i)/2)},\qquad
 B(q,s)=\prod_{j=2}^q\frac{\Gamma((j+s)/2)}{\Gamma(j/2)} .$$ An empty product equals one.*





*Proof.* Take a standard Gaussian $q\times(q+1)$ matrix $M$ with columns $R_iU_i$. The $R_i$ are independent $\chi_q$ radii, independent of $U$. Its signed cofactor vector $W$ has norm $N=\det(MM^\top)^{1/2}$ by Cauchy–Binet. Orthogonal invariance on the right makes its null line uniform conditionally on $N$. Therefore the absolute coordinates of $W/N$ have the law of those of a uniform $V\in S^q$, independently of $N$. Row Gram–Schmidt gives $N$ the law of a product of independent $\chi_j$, $j=2,\ldots,q+1$. Comparing rows and columns, $$\mathbb EN^s\;\mathbb E\prod_i|V_i|^{a_i}
    =\mathbb E\prod_i|W_i|^{a_i}
    =\mathbb E\prod_i D_i^{a_i}\;\prod_i\mathbb ER_i^{s-a_i}.$$ The squares of the coordinates of $V$ have the symmetric Dirichlet law with parameter $1/2$. Substitute its moment formula and $\mathbb E\chi_j^t=2^{t/2}\Gamma((j+t)/2)/\Gamma(j/2)$. Powers of two cancel since $\sum_i(s-a_i)=qs$; the Dirichlet prefactor cancels the last row factor. This is the stated expression. ◻



# From moments to one coefficient

For integer $s$ the multinomial theorem and <a href="#sign" data-reference-type="eqref" data-reference="sign">[sign]</a> give the positive finite sum $$H(q,s)=2^{-q}B(q,s)s![z^s]
 \left(\sum_{a=0}^s
 \frac{\Gamma((1+a)/2)\Gamma(q/2)}
      {a!\sqrt\pi\,\Gamma((q+s-a)/2)}z^a\right)^{q+1}.$$ When $q+s=d+1$, gamma duplication converts the coefficient of $z^a$ inside parentheses to $$2^{-a}\frac{\Gamma(q/2)}{\Gamma((d+1)/2)}
 \binom{(d-1)/2}{a/2}.$$ For the outer factors, cancellation in the two products gives $$b_{dq} B(q,s)=
 \frac{\pi^{q(d-q)/2}\sqrt\pi\,\Gamma((d+1)/2)}
 {\Gamma(s/2)\Gamma((s+1)/2)}.$$ Using $\Gamma(s/2)\Gamma((s+1)/2)=2^{1-s}\sqrt\pi\,\Gamma(s)$ now simplifies the coefficient in <a href="#old" data-reference-type="eqref" data-reference="old">[old]</a> to $$\frac{b_{dq}\sigma_q^{q+1}}{\kappa_d^q}H(q,s)
       =s\,c_d^q [z^s]G_d(z)^{q+1}.$$ To sum, expand $m[z^d]G'_d(1+c_d zG_d)^{m-1}$. Its $q$th term is $$m\binom{m-1}{q}c_d^q [z^{d-q}]G'_dG_d^q
 =\binom m{q+1}s\,c_d^q[z^s]G_d^{q+1}.$$ The $q=0$ term vanishes since $\deg G'_d=d-1$, as do the terms with $q>d$. This proves the theorem.

For $m=2$ only $q=1$ occurs, giving $2^d/\binom{2d}{d}$. In $d=2$ the two coefficients of $\binom m2,\binom m3$ in <a href="#old" data-reference-type="eqref" data-reference="old">[old]</a> are $8,12$ before the common denominator, giving $m/(2m-1)$. For fixed $d$ and $m\to\infty$ only the leading degree, $q=d$, contributes to the limit. From <a href="#sign" data-reference-type="eqref" data-reference="sign">[sign]</a> at $s=1$ and the lemma with just one nonzero exponent it is $$\lim_{m\to\infty}p_m(B^d)=
 \frac{\kappa_d}{2^d}\,
 \frac{\Gamma((d+1)/2)}{\sqrt\pi}
 \left(\frac{\Gamma(d/2)}{\Gamma((d+1)/2)}\right)^d.$$ In $d=3$ this equals $\pi^2/48$.

# Related work

The maximizing bodies, geometric reduction, and planar and two-point formulas are due to earlier work (Bauer and Schneider 1995; Schneider and Weil 2008). Edelsbrunner, Nikitenko and Reitzner (Edelsbrunner, Nikitenko, and Reitzner 2017) computed one- and two-cone moments and low-dimensional Poisson–Delaunay constants. The lemma evaluates the joint moments of all the cones, as needed in every dimension in <a href="#old" data-reference-type="eqref" data-reference="old">[old]</a>; it does not evaluate arbitrary off-diagonal Poisson–Delaunay constants. Saint-Mont (Saint-Mont 2004) studied a ball defined by an independently sampled center and a second sample point, a different experiment.

# AI Usage

OpenAI Dot found the Gaussian cofactor calculation, simplified the resulting sum to one coefficient, checked the literature and prepared this note.

# AI Reviewers

An independent OpenAI Dot review checked the source question, the sign averaging, the Gaussian cofactor and Dirichlet moment argument, the dimensional normalizations, the low-dimensional examples and the limiting constant. No human or proof-assistant verification is claimed.





Bauer, Christina, and Rolf Schneider. 1995. “Extremal Problems for Geometric Probabilities Involving Convex Bodies.” *Advances in Applied Probability* 27 (1): 20–34. <https://doi.org/10.2307/1428092>.





Edelsbrunner, Herbert, Anton Nikitenko, and Matthias Reitzner. 2017. “Expected Sizes of Poisson–Delaunay Mosaics and Their Discrete Morse Functions.” *Advances in Applied Probability* 49 (3): 745–67. <https://doi.org/10.1017/apr.2017.20>.





Saint-Mont, Uwe. 2004. “The Probability That a Random Ball Is Contained in a Given Ball.” *Journal of Interdisciplinary Mathematics* 7: 337–40. <https://doi.org/10.1080/09720502.2004.10700378>.





Schneider, Rolf. 2004. “Discrete Aspects of Stochastic Geometry.” In *Handbook of Discrete and Computational Geometry*, 2nd ed. Chapman; Hall/CRC. <https://home.mathematik.uni-freiburg.de/rschnei/Handbook.Schneider.pdf>.





Schneider, Rolf, and Wolfgang Weil. 2008. *Stochastic and Integral Geometry*. Springer. <https://doi.org/10.1007/978-3-540-78859-1>.




