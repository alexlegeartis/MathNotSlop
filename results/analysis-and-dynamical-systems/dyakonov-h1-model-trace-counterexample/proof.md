# Original question

Let $B$ be an interpolating Blaschke product with zeros $a_j$ in the unit disk $\mathbb D$. Define the trace of $K_B^1=H^1\cap B\overline{zH^1}$ on the zero sequence. Dyakonov conjectures:

> In order that a sequence of complex numbers $\{w_k\}$ belong to $K_B^1|_{\{a_k\}}$, it is necessary and sufficient that $$\sum_j (1-|a_j|)|w_j|<\infty,
>   \qquad
>   \sum_k(1-|a_k|)|\widetilde w_k|<\infty,
>   \quad
>   \widetilde w_k=\sum_j\frac{w_j}{B'(a_j)(1-a_j\overline{a_k})}.$$ *Dyakonov (2018), Conjecture 1, p. 3. (Dyakonov 2018)*

These are equations (8)–(10) of (Dyakonov 2018).

# Related Work

The question also appears as Problem 9.20 of (Hayman and Lingham 2019); the original author reported it open in 2022 (Dyakonov 2022). Necessity is due to Dyakonov. We show sufficiency fails, without claiming a full description of the trace space.

# Counterexample

For integers $j\ge1$ set $\delta_j=2^{-j^2}$, $a_j=1-\delta_j$, $c_j=j^{-3}$. Let $B(z)=\prod_j (a_j-z)/(1-a_jz)$ and $w_j=c_jB'(a_j)$. The Blaschke condition follows from $\delta_{j+1}/\delta_j\le1/8$. For $x=1-d$ and $y=1-e$ in $(0,1)$, their pseudohyperbolic separation is $$\rho(x,y)=\frac{|d-e|}{d+e-de}\ge\frac{1-q}{1+q},\qquad q=\min(d/e,e/d).$$ At $a_j$ the $i$-th nonvanishing factor has $q\le8^{-|i-j|}$; therefore $\inf_j\prod_{i\ne j}\rho(a_i,a_j)>0$ (use $\log[(1-q)/(1+q)]\ge-4q$ for $0\le q\le 1/2$). By Carleson’s interpolation criterion $B$ is interpolating. In particular its zeros are simple.

Schwarz–Pick gives $\delta_j|B'(a_j)|\le 1/(1+a_j)\le1$, hence $\sum_j\delta_j|w_j|\le\sum_jc_j<\infty$. The sequence transform in the conjecture is $$\widetilde w_k=\sum_j\frac{w_j}{B'(a_j)(1-a_j\overline{a_k})}
=\sum_j\frac{c_j}{1-a_ja_k}.$$ It converges absolutely for each fixed $k$ by $1-a_ja_k\ge\delta_k$. Also $1-a_ja_k\ge\max(\delta_j,\delta_k)$, so $$\sum_k\delta_k|\widetilde w_k|
\le\sum_j c_j\left(j+\sum_{k>j}8^{-(k-j)}\right)<\infty.$$ Thus both weighted $\ell^1$ tests are satisfied.

# The forced conjugate function is not H¹

Suppose $f\in K_B^1=H^1\cap B\overline{zH^1}$ and $f(a_j)=w_j$ for every $j$. There is $g\in H^1$ such that $f^*(\zeta)=B^*(\zeta)\overline{\zeta}\,\overline{g^*(\zeta)}$ a.e. on the unit circle, with stars denoting radial boundary values. We prove $g(z)=\sum_j c_j/(1-a_j z)$ at all interior $z$, a justified extension of the author’s residue calculation (12)–(13) beyond sample points.

Let $r_n=1-\sqrt{\delta_n\delta_{n+1}}$; then $a_n<r_n<a_{n+1}$. The minimum of $|(a_i-\zeta)/(1-a_i\zeta)|$ on $|\zeta|=r_n$ is attained at $\zeta=r_n$: its squared magnitude is $(a_i^2+r_n^2-2a_ir_n\cos t)/(1+a_i^2r_n^2-2a_ir_n\cos t)$, decreasing in $\cos t$. In the bound above the ratios obey $q_i\le 8^{-(n-i+1/2)}$ for $i\le n$, and $q_i\le8^{-(i-n-1/2)}$ for $i\ge n+1$. Their sum is bounded independently of $n$, and each is below $1/2$. Thus $|B(\zeta)|\ge b>0$ on every such circle. For fixed $z\in\mathbb D$ the residue theorem yields $$\frac1{2\pi i}\int_{|\zeta|=r_n}\frac{f(\zeta)}{B(\zeta)(1-\bar z\zeta)}\,d\zeta
=\sum_{j\le n}\frac{c_j}{1-a_j\bar z}.$$ The right side converges absolutely. On the left parameterize $\zeta=r_ne^{it}$. Hardy H¹ radial L¹ convergence replaces $f(r_ne^{it})$ by $f^*(e^{it})$ with an $o(1)$ error using $b$ and $1-|z|$. The remaining multiplier converges a.e. and is uniformly bounded, hence dominated convergence against $|f^*|$ applies. Using $\zeta f^*(\zeta)/B^*(\zeta)=\overline{g^*(\zeta)}$, the limit is $\overline{g(z)}$ by the boundary Cauchy formula for $g\in H^1$. This forces the claimed $g$.

For every $0<t<1$, $0<r<1$, each term in $\operatorname{Im} g(re^{it})$ is nonnegative, since $$\operatorname{Im}\frac1{1-a_jre^{it}}
=\frac{a_jr\sin t}{|1-a_jre^{it}|^2}.$$ Integrating each term gives exactly $\log|1-a_jr e^{i}|-\log(1-a_jr)$, by differentiation with respect to the angle. For each fixed $j$ this tends as $r\uparrow1$ to $j^2\log 2+\log|1-a_je^{i}|$. The last log is uniformly bounded below since $|1-u e^{i}|\ge\sin 1$ for $u\in[0,1]$. By Fatou for the nonnegative series, $$\liminf_{r\uparrow 1}\int_0^1|\operatorname{Im}g(re^{it})|\,dt
\ge \sum_j j^{-3}(j^2\log 2+\log|1-a_je^{i}|)=\infty.$$ This contradicts $g\in H^1$. The weighted $\ell^1$ conditions are therefore not sufficient, even for an interpolating radial sequence approaching a single boundary point.

# AI Usage

An OpenAI Dot research agent derived the radial sequence, the two weighted estimates, the contour argument, and the obstruction to $H^1$ interpolation. The proof uses no computational experiment or formal assistant.

# AI Reviewers

A separate OpenAI Dot agent independently checked the original conjecture, the interpolation and summability estimates, and the contour and Hardy-space argument.





Dyakonov, Konstantin M. 2018. “Interpolating by Functions from Model Subspaces in $H^1$.” *Integral Equations and Operator Theory* 90: Article 42. <https://doi.org/10.1007/s00020-018-2451-9>.





———. 2022. “Interpolation and Duality in Spaces of Pseudocontinuable Functions.” *Mathematische Zeitschrift* 302: 1477–88. <https://doi.org/10.1007/s00209-022-03109-1>.





Hayman, Walter K., and Eleanor F. Lingham. 2019. *Research Problems in Function Theory*. Springer. <https://doi.org/10.1007/978-3-030-25165-9>.




