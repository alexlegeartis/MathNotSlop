# Original question

Write $T(\lambda_1,\lambda_2)$ for the maximum of independent exponential random variables with positive rates $\lambda_1,\lambda_2$. Use $T(\lambda)\ge_{\mathrm{lr}}T(\mu)$ when $f_\lambda/f_\mu$ is nondecreasing on $(0,\infty)$, where the $f$’s denote the densities. Sort each rate pair and assume $\lambda_1<\mu_1$. The direction of the rate change is $(1,k)$, with $k=(\mu_2-\lambda_2)/(\mu_1-\lambda_1)$. Emanouilidis and Wang asked for the sharp threshold.

> “which is the smallest number $\delta$, such that, in the direction $(1,\delta)$, there is no likelihood ratio order?” *[Emanouilidis–Wang, Section 4, p. 255 (2019)](https://doi.org/10.22436/jmcs.019.04.05)*

The question is when the comparison ceases to be guaranteed for every pair of rate vectors, not when it fails for one fixed pair.

# Exact threshold

For $r\ge0$, set $b(r)=\int_0^1e^{rv}\,dv$, and set $a(r)=b'(r)/b(r)$. For $x,s\ge0$ put $y=x+s$, $U=b(y)/b(x)$, and $$\label{eq:J}
 J_k(x,s)=1+k+s(a(x)-ka(y))+U+k/U
             +2a(x)/b(y)+2ka(y)/b(x).$$ Define $k_-=10.66364827$, $k_+=10.66364829$, and $\mathcal R=[6.30,6.36]\times[2.76,2.77]$.



**Theorem 1**. *The inequality $T(\lambda)\ge_{\mathrm{lr}}T(\mu)$ holds for every admissible pair in direction $(1,k)$ precisely when $-1\le k\le k_*$. The endpoint $k_*\in(k_-,k_+)$ is the $k$-coordinate of the unique triple $(x,s,k)$ in $\mathcal R\times[k_-,k_+]$ satisfying $$J_k(x,s)=\partial_xJ_k(x,s)=\partial_sJ_k(x,s)=0.$$ Throughout the admissible range, the density ratio is strictly increasing for every such pair.*



#### The sign test.

The maximum has density $f_\lambda(t)=\lambda_1e^{-\lambda_1t}+\lambda_2e^{-\lambda_2t}
-(\lambda_1+\lambda_2)e^{-(\lambda_1+\lambda_2)t}$. With $x=\lambda_1t$, $y=\lambda_2t$, Wang–Cheng’s normalization (Wang and Cheng 2021) reads $$-t\frac{f'_\lambda(t)}{f_\lambda(t)}
 =\Phi(x,y):=\frac{y b(x)+x b(y)-2}{b(x)+b(y)} .$$ The direction $(1,k)$ works universally exactly when $\Phi_x+k\Phi_y\ge0$ on the positive sorted chamber. Sufficiency follows by integrating along the segment between the scaled rate pairs. Conversely, a negative derivative at an interior point gives a short segment in direction $(1,k)$ for which the density-ratio derivative is negative at $t=1$. Continuity covers a sign failure on the boundary. Since $f_\lambda/f_\mu$ tends to infinity for $\lambda_1<\mu_1$, the reverse order cannot hold for these counterexamples.

Set $s=y-x$ after taking the two partial derivatives. Removing the positive common factor $b(x)b(y)/(b(x)+b(y))^2$ gives the respective normalized values $$G=s a(x)+1+U+\frac{2a(x)}{b(y)},\qquad
 H=-s a(y)+1+1/U+\frac{2a(y)}{b(x)} .$$ Thus $J_k=G+kH$ and $G>0$.

#### The slope $-1$ and the noncompact part.

Under the exponential tilt of the uniform law on $[0,1]$, $a(r)$ is the mean and $a'(r)$ is the variance. Thus $\frac12\le a(r)<1$ and $0<a'(r)\le1/4$. Since $b(x)\ge1$, $U\ge1$, and $d=a(y)-a(x)\le s/4$, $$\begin{split}
 J_{-1}
 &=s(a(x)+a(y))+(1-1/U)(U+1)
      -\frac{2}{b(x)}[d+a(x)(1-1/U)]\\
 &\ge s(a(x)+a(y))-2d+(1-1/U)(U+1-2a(x))
 \ge s/2 .
 \end{split}$$ As $x,y$ approach zero, $G,H$ both tend to $3$, so slopes $k<-1$ fail at some point with $0<x<y$.

For $0\le k\le10.67$, it suffices to check $\mathcal D=[0,100]\times[1,10]$. Indeed $H>0$ for $s\le1$. If $s\ge10$, then $\log U\ge s/2$, $G\ge e^{s/2}$, and $-H<s-1$. The ratio $e^{s/2}/(s-1)$ increases there and $e^5/9>10.67$. For $x\ge100$ and $s\in[1,10]$, the identity $a(r)=1/(1-e^{-r})-1/r$ gives $a(r)\ge0.99$ for $r\ge x$. In particular $0.99s\le\log U\le s$. Hence $J_{10.67}$ is bounded below by the strictly convex function $$f(s)=0.99s+1+e^{0.99s}-10.67(s-1-e^{-s}).$$ Its supporting line at $s=2.4$ is positive throughout $[1,10]$, since $f(2.4)>0.16$ and $|f'(2.4)|<0.01$. The verifier checks these point estimates using rational exponential bounds. Positivity for the other slopes follows by interpolating between $J_{10.67}$ and $G=J_0>0$.

#### The compact calculation.

The accompanying verifier establishes $$\begin{array}{ll}
 J_{k_-}>0&\text{on }\mathcal D,\\
 J_{k_+}>0&\text{on }\mathcal D\setminus\mathcal R,\\
 J_{k_+}(6.329766,\,2.7654005)<0,&\\
 \nabla^2_{x,s}J_k\text{ is positive definite}
     &\text{on }\mathcal R,\quad k_-\le k\le k_+.
 \end{array}$$ At $k_-$, the supporting plane at $v_0=(6.329766,2.7654005)$ bounds $J_{k_-}$ below on $\mathcal R$ by convexity. The verifier evaluates this plane over the rectangle and proves that its lower bound is greater than $9.77\cdot10^{-9}$. On $\mathcal D\setminus\mathcal R$ use $J_{k_-}=(k_-/k_+)J_{k_+}+(1-k_-/k_+)G>0$. Thus $J_{k_-}>0$ on $\mathcal D$. The continuous function $k\mapsto\min_{\mathcal D}J_k$ has a zero at some $k_*\in(k_-,k_+)$. The minimizing point lies in $\mathcal R$, by interpolating the positivity outside it at the two endpoints, and in the interior of $\mathcal D$. Thus the gradient vanishes. The Hessian bound gives uniqueness of the point in $\mathcal R$. At the zero, $G>0$ and $k_*>0$ imply $H<0$, so every $k>k_*$ fails at this very point. Interpolating between $J_{-1}$ and $J_{k_*}$ proves the stated range. More generally, any zero stationary point in the given three-dimensional box minimizes $J_k$ over $\mathcal R$; exterior positivity and the negative $H$ at that zero imply $k=k_*$. This proves the claimed exact characterization. At $k_*$, a genuine segment of rate changes meets the unique zero at most once. At $k=-1$, the segment is off the diagonal except possibly at an endpoint, and $J_{-1}\ge s/2$. In both cases the integrated directional derivative is strictly positive for every $t>0$; interpolation gives the same conclusion for intermediate slopes.

# Reproducing the calculation

Run `node verify.js`. All acceptance decisions use integer arithmetic on interval endpoints in units of $10^{-28}$, rounding outward. The exponential is evaluated at one 256th of its argument by a Taylor sum through degree 25, with remainder at most $2(1/2)^{26}/26!<10^{-28}$, followed by eight squarings. Reciprocals give the negative-argument values. For $r\le1$, the series for $b$ and $b'$ uses the coefficients $1/[j!(j+m+1)]$, $m=0,1$, up to $j=31$, and has remainder at most $2/32!$. Elsewhere $b(r)=(e^r-1)/r$. The code uses monotonicity of $b,a,U$ on coordinate intervals to enclose these functions and explicit derivatives for the first- and second-order tests.

The upper-slope check recursively bisects closed boxes. A box is certified positive by interval evaluation, or by the value at its midpoint and interval bounds for the gradient across the whole box. There are 920 positive leaves and 14 leaves contained in $\mathcal R$. The Hessian test on $\mathcal R$ checks its first leading minor and its determinant. The derivative formulas and exact verification receipt are included with the source.

# Related work

Balakrishnan and Zhao (Balakrishnan and Zhao 2013) asked for sharper sufficient conditions. Emanouilidis and Wang (Emanouilidis and Wang 2019) proved the slope guarantee through $5$ and posed the sharp question. Wang and Cheng (Wang and Cheng 2021) improved the guaranteed slope to $10$, gave failure at $12$, and reported a numerical estimate around $10.78$ while leaving endpoint inclusion separate. The result here gives the exact threshold and includes the endpoint; there is no smallest failing slope on the upper side. It does not classify individual pairs outside the universal range.

# AI Usage

OpenAI Dot developed the tail reduction and exact critical-point characterization, implemented and ran the integer interval verifier, and checked the earlier formulations of the question.

# AI Reviewers

An independent OpenAI research agent checked the likelihood-ratio reduction, the tail and critical endpoint arguments, the derivative formulas, and the source scope, and replayed the original certificate. A separate independent OpenAI audit checked and replayed the final, simplified certificate, including the supporting-plane bound.





Balakrishnan, N., and Peng Zhao. 2013. “Ordering Properties of Order Statistics from Heterogeneous Populations: A Review with an Emphasis on Some Recent Developments.” *Probability in the Engineering and Informational Sciences* 27 (4): 403–43. <https://doi.org/10.1017/S0269964813000156>.





Emanouilidis, Emanuel, and Jiantian Wang. 2019. “A Note on Likelihood Ratio Ordering Between Parallel Systems with Two Exponential Components.” *Journal of Mathematics and Computer Science* 19 (4): 251–57. <https://doi.org/10.22436/jmcs.019.04.05>.





Wang, Jiantian, and Bin Cheng. 2021. “On Likelihood Ratio Ordering of Parallel Systems with Heterogeneous Exponential Components.” *Statistics and Probability Letters* 175: 109118. <https://doi.org/10.1016/j.spl.2021.109118>.




