# Sharp fixed-size upper Turán constants for Jensen power gaps (2009)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## The question

Let $n\ge2$, $x_i,p_i>0$, $\sum_i p_i=1$, with the $x_i$ not all equal. Define

$$
d_t^{(n)}=\sum_{i=1}^n p_i x_i^t-\left(\sum_{i=1}^n p_ix_i\right)^t .
$$

Strict convexity gives $d_t^{(n)}>0$ for $t>1$. In [Simić, A note on differences of power means (2009), Question 2, p.39](https://ftp.gwdg.de/pub/EMIS/journals/PIMB/100/n100p035.pdf#page=5), the author asks whether there is a finite constant $C_{m,n}$ independent of both the values $x_i$ and the weights $p_i$, such that

$$
d_{m-1}^{(n)}d_{m+1}^{(n)}\le C_{m,n}(d_m^{(n)})^2
$$

for each pair of integers $m,n\ge2$, and explicitly asks for its sharp value. The defining expression extends naturally to $d_1^{(n)}=0$, needed at $m=2$. The preceding Question 1 is already answered in the source: a constant uniform in $n$ fails at $m=3$ by a binomial construction with $n$ tending to infinity. The present theorem concerns the fixed-size question.

## Theorem

For every real $m\ge2$ and integer $n\ge2$, the supremum of the quotient over the admissible positive sequences is

$$
C_{m,n}=
\begin{cases}
0,&m=2,\ n\ge2,\\
1,&m>2,\ n=2,\\
+\infty,&m>2,\ n\ge3 .
\end{cases}
$$

When $m>2$ and $n=2$, the quotient is strictly less than one but its supremum is one. The original integer-exponent question is contained in this statement.

## Proof

For $m=2$, $d_1=0$ immediately gives a zero quotient.

### Two points

Write $x>y>0$, $p,q>0$, $p+q=1$ and $z=px+qy$. Let

$$
d(t)=px^t+qy^t-z^t,\qquad u=\log(z/y)>0,\quad v=\log(x/z)>0 .
$$

For a finite exponential sum $D(t)=\sum_i a_i e^{b_it}$, direct expansion gives

$$
DD''-(D')^2=\sum_{i<j}a_i a_j(b_i-b_j)^2e^{(b_i+b_j)t}.
$$

Applied to $d$, this yields

$$
G(t):=\frac{d(t)d''(t)-d'(t)^2}{(xy)^t}
=pq(u+v)^2-pv^2e^{ut}-qu^2e^{-vt}.
$$

It follows that $G''(t)=-pv^2u^2e^{ut}-qu^2v^2e^{-vt}<0$. At $t=1$, $d(1)=0$ and strict convexity of $x\log x$ gives

$$
d'(1)=px\log x+qy\log y-z\log z>0 .
$$

Thus $G(1)<0$. The mean identity is $1=pe^v+qe^{-u}$, so

$$
\frac qp=\frac{e^v-1}{1-e^{-u}},\qquad
\frac{qu e^{-v}}{pv e^u}=\frac{u}{e^u-1}\frac{1-e^{-v}}{v}<1.
$$

Therefore $G'(1)=uv(qu e^{-v}-pv e^u)<0$. Strict concavity of $G$ implies $G(t)<0$ for $t\ge1$. Since $d(t)>0$ for $t>1$,

$$
(\log d)''(t)=\frac{(xy)^tG(t)}{d(t)^2}<0 .
$$

Consequently $d(m-1)d(m+1)<d(m)^2$ for every $m>2$, by strict midpoint concavity.

To see sharpness, take $x=1,\ y=\varepsilon^2$ and $p=\varepsilon/(1+\varepsilon),\ q=1/(1+\varepsilon)$, with $0<\varepsilon<1$. All values and weights are strictly positive, and the mean is exactly $z=\varepsilon$. For fixed $t>1$,

$$
d(t)=\frac{\varepsilon+\varepsilon^{2t}}{1+\varepsilon}-\varepsilon^t
\sim\varepsilon\qquad(\varepsilon\downarrow0).
$$

Thus the quotient at $m>2$ tends to one and $C_{m,2}=1$.

### Three or more points

Fix $m>2$. Choose support values $1,2,R$ for $R>2$, with respective weights $(1-w_R)/2,(1-w_R)/2,w_R$, where $w_R=R^{-m-1/2}$. The mean $z_R=(1-w_R)3/2+w_R R$ tends to $3/2$. For $t=m-1,m$ the tail moment $w_RR^t$ tends to zero, hence

$$
d_t^{(3)}\longrightarrow A_t:=\frac{1+2^t}{2}-(3/2)^t>0.
$$

But at exponent $m+1$, the tail contributes exactly $R^{1/2}$, so $d_{m+1}^{(3)}=R^{1/2}+O(1)$. The quotient therefore satisfies

$$
\frac{d_{m-1}^{(3)}d_{m+1}^{(3)}}{(d_m^{(3)})^2}\sim
\frac{A_{m-1}}{A_m^2}\sqrt R\longrightarrow+\infty.
$$

For $n>3$, split the weight at $1$ into $n-2$ positive weights, preserving every moment and gap. If distinct entries were required, arbitrarily small perturbations preserve arbitrarily large quotients by continuity. This proves the complete classification. $\square$

## Relation to earlier inequalities

For integer exponents, another direct check of the two-point result is the identity

$$
d_k=(x-z)(z-y)h_{k-2}(x,z,y),
$$

where $h_j$ is the complete homogeneous symmetric polynomial, obtained by taking the divided difference of the monomial at $y,z,x$. Let $q_j=\sum_{\ell=0}^j z^\ell y^{j-\ell}$; then $q_j^2-q_{j-1}q_{j+1}=(zy)^j>0$ for $j\ge1$. With $H_j=h_j(x,z,y)$, the recursion $H_j=xH_{j-1}+q_j$ gives

$$
H_j^2-H_{j-1}H_{j+1}=q_jH_j-q_{j+1}H_{j-1}>0.
$$

For the last inequality, compare the decreasing quotients $q_{k+1}/q_k$ term by term in $H_j=\sum_{k=0}^j x^{j-k}q_k$. Convolution preservation of log-concavity is classical; see [Bullen, Handbook of Means and Their Inequalities (2003), Chapter I, Theorem 6](https://doi.org/10.1007/978-94-017-0399-4). The derivative proof above works directly for real exponents.

[Simić's earlier paper (2007, Theorems 2.1–2.2)](https://doi.org/10.1155/2007/37359) studies log-convexity of the normalized gap $d_t/[t(t-1)]$. [Anwar and Pečarić (2009), pp.82–83, Theorem 4](https://files.ele-math.com/articles/mia-12-07.pdf#page=2) identified a gap in that proof and supplied the corrected and generalized positive-linear-functional result. These are lower, rather than upper, Turán bounds. [Simić (2006), Theorems 2.1 and 2.6](https://link.springer.com/content/pdf/10.1155/JIA/2006/91420.pdf#page=2) concerns Appell polynomials with hypotheses on their generating coefficients or roots. The moment inequalities of [Simić (2008)](https://doi.org/10.1016/j.spl.2008.03.007) and [Simić (2009)](https://doi.org/10.1016/j.spl.2009.08.003) concern the lower side, the latter for real-line laws. [Kouba (2014)](https://arxiv.org/abs/1006.1460v1) studies ratios of differences of powers of two-variable means, not the three-gap quotient above.

The final line of [Simić (2009), p.39](https://ftp.gwdg.de/pub/EMIS/journals/PIMB/100/n100p035.pdf#page=5) suggests a lower estimate of the form $(1+C/m^2)^{n-1}$ following the large-$n$ example. If $C>0$, this cannot apply uniformly to all indices in Question 2, since the binary optimum is one and the natural $m=2$ endpoint is zero. The preceding large-$n$ example answering Question 1 is unaffected. The present result determines exactly the fixed-size constants, with the real-exponent formulation as a strengthening.

## AI Usage

OpenAI Dot developed the two-point log-concavity argument, the sharpness limit, and the three-point unboundedness construction.

## AI Reviewers

A separate OpenAI Dot agent independently checked the exact historical question, the complete proof including limiting cases, and the relevant earlier results.
