# Convex counterexamples for consecutive dual quermassintegral ratios (2014)

## Original question and theorem

On [p. 1099 of Zhao and Li (2014)](https://files.ele-math.com/articles/mia-17-81.pdf#page=5), a separately stated question, attributed to Li's 2004 dissertation, asks for which integers $0\le i\le n-3$ the inequality

$$
\frac{\widetilde W_i(K\widetilde+ L)}{\widetilde W_{i+1}(K\widetilde+L)}
\le \frac{\widetilde W_i(K)}{\widetilde W_{i+1}(K)}
+\frac{\widetilde W_i(L)}{\widetilde W_{i+1}(L)}
$$

holds for every pair of convex bodies. Here radial Minkowski addition adds the radial functions of bodies containing the origin in their interiors.

**Theorem.** For every $n\ge3$ and every $0\le i\le n-3$, there are origin-symmetric smooth convex bodies with strictly positive principal curvatures that strictly violate the inequality, even though their radial sum is an ellipsoid. Universal validity is confined to the two previously known indices $i=n-2,n-1$.

## Proof

Let $\sigma$ be the uniform probability measure on the unit sphere, and write $p=n-i$. The dual quermassintegrals are the coefficients of the radial volume polynomial of $K\widetilde+ tB$ (source p. 1097). Comparing the coefficients with the polar-coordinate formula $V(K\widetilde+ tB)=\frac1n\int(\rho_K+t)^n\,dS$ gives $\widetilde W_i(K)=\frac1n\int\rho_K^{n-i}\,dS$. The ratio of interest is thus

$$
F_p(r)=\frac{\int r^p\,d\sigma}{\int r^{p-1}\,d\sigma},
\qquad F_p(cr)=cF_p(r)\quad(c>0).
$$

For $p=1$, the integral is additive. For $p=2$, let $A=\int r$, $B=\int s$; pointwise weighted Cauchy–Schwarz gives $(r+s)^2/(A+B)\le r^2/A+s^2/B$. Integrating proves the known endpoint result, with equality precisely for proportional radial functions.

Fix $p\ge3$. The ellipsoid $E_R$ with semiaxes $(R,\ldots,R,1)$ has radial function

$$f_R(u)=\bigl(R^{-2}(1-u_n^2)+u_n^2\bigr)^{-1/2}.$$

On $|u_n|\le1/R$ it is at least $R/\sqrt2$. This equatorial band has $\sigma$-measure at least $c_n/R$ when $R\ge2$, because the density of $u_n$ is proportional to $(1-z^2)^{(n-3)/2}$ and is bounded below near zero. Therefore $A_R=\int f_R^p\ge c_n2^{-p/2}R^{p-1}\to\infty$. Hölder gives $\int f_R^{p-1}\le A_R^{(p-1)/p}$ and $F_p(f_R)\ge A_R^{1/p}\to\infty$. On the two caps $|u_n|>3/4$, in contrast, $f_R<4/3$. Fix finite $R$ sufficiently large that $(p-2)F_p(f_R)>4p/3$, and set $f=f_R$.

Let $\psi$ be a nonzero nonnegative smooth bump supported in a compact subinterval of $(9/16,1)$ and put $g(u)=u_1u_n\psi(u_n^2)$. It is nonzero, smooth, antipodally even, supported within the two caps and odd under $u_1\mapsto-u_1$, under which $f$ is invariant. Define $H(t)=F_p(f+tg)$ for small $t$. The first derivatives of both numerator and denominator at zero vanish, and $H(-t)=H(t)$. Differentiation is valid by uniform positivity and smoothness for small $t$. Thus

$$
H''(0)=\frac{p-1}{\int f^{p-1}\,d\sigma}\int f^{p-3}
[pf-(p-2)H(0)]g^2\,d\sigma<0.
$$

The bracket is strictly negative on the nonzero set of $g$. Hence $H(t)<H(0)$ for sufficiently small nonzero $t$.

For such $t$, each $r_\pm=f\pm tg$ is smooth, positive and even. Form the one-homogeneous gauges $Q_\pm(x)=|x|/r_\pm(x/|x|)$ for $x\ne0$ and $Q_\pm(0)=0$. The unperturbed gauge is $Q_0(x)=(x^TDx)^{1/2}$ with $D=\operatorname{diag}(R^{-2},\ldots,R^{-2},1)>0$. For unit $u$ and nonzero $v\perp u$,

$$
v^T\nabla^2Q_0(u)v=
\frac{(v^TDv)(u^TDu)-(v^TDu)^2}{(u^TDu)^{3/2}}>0 .
$$

Strict Cauchy–Schwarz and compactness give a positive minimum over unit $u,v$ with $u\cdot v=0$. The $C^2$ convergence $Q_\pm\to Q_0$ near the unit sphere preserves this positivity for small $t$. Positive homogeneity makes the radial direction a Hessian kernel. Consequently every line missing zero has a convex restriction, and every line through zero has the convex restriction $Q_\pm(av)=|a|Q_\pm(v)$. The gauges are convex, so their sublevel unit balls $K,L$ are compact, full-dimensional, origin-symmetric convex bodies with radial functions $r_+,r_-$. Their boundaries are smooth by Euler's identity $\nabla Q_\pm(x)\cdot x=1$ on the unit level set. No nonzero tangent vector there is radial, so the Hessian quadratic form is positive on every nonzero tangent vector. Dividing by $|\nabla Q_\pm|$ proves strict positivity of all principal curvatures.

Finally $\rho_K+\rho_L=2f$, so $K\widetilde+L=2E_R$ is an ellipsoid. But

$$F_p(r_++r_-)=2H(0)>H(t)+H(-t)=F_p(r_+)+F_p(r_-).$$

This proves the theorem.

## Related work

[Zhao and Li (2014), Theorems 3.1–3.2](https://files.ele-math.com/articles/mia-17-81.pdf) state the negative general result on the larger class of star bodies. That nonuniversality does not imply a convex counterexample. Our proof gives the exact narrower convex-body witnesses; no separate novelty claim for their broader theorem. The known positive endpoint indices are credited to [Li and Leng (2005)](https://doi.org/10.1016/S0252-9602(05)60013-6). [Zhang, Wang and Zhang (2015), Theorem 1.1](https://doi.org/10.1186/s13660-015-0871-5) involves mixed dual quermassintegral quotients with a third body held fixed, rather than the unmixed sum and summands. The 2004 attribution comes from the later coauthor paper; full dissertation pp. 35–36 were not directly accessed.

## AI Usage and review

The mathematical research, proof and source investigation were carried out by OpenAI Dot. A separate OpenAI Dot researcher independently reviewed the mathematical argument, source scope, and priority. This note has not been human-reviewed or formally verified.
