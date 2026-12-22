# Original question

Conjecture 4.1 in Gautschi’s 1997 paper (Gautschi 1997, 112–13), attributed to Milovanović (Spalević 2014, 54), asks whether the $(2n-1)$-point rule on the zeros of $P_n^{(\alpha,\beta)}$ and $P_{n-1}^{(\alpha+1,\beta+1)}$ has nonnegative coefficients for every $n\ge1$. The integration weight is $(1-x)^{\alpha+1/2}(1+x)^{\beta+1/2}$, with $\alpha,\beta>-1$. Gautschi’s printed (4.2) repeats $1-x$; the second factor has the intended $1+x$ in Spalević’s account (Spalević 2014, 54).

#### Result.

Let $w(x)=(1-x)^\alpha(1+x)^\beta$ and $W_u(x)=(1-x^2)^u w(x)$. For $0<u\le1$ every weight of the same rule is strictly positive; at $u=0$ the extra derivative-node weights vanish and the others are positive. For each fixed $u\notin[0,1]$ there are admissible parameters already at $n=2$ giving a negative weight.

# A Gaussian identity

For an $m$-node Gaussian formula with measure $\mu$, let $p_m$ be its orthogonal polynomial and $E_m$ its integral-minus-quadrature error. For real $z\notin[-1,1]$, $$E_m[(z-x)^{-1}]=\frac{1}{p_m(z)^2}
       \int_{-1}^1\frac{p_m(x)^2}{z-x}\,\mathrm d\mu(x).$$ Indeed, $(p_m(z)^2-p_m(x)^2)/(z-x)$ is a polynomial of degree at most $2m-1$, and $p_m$ vanishes on the Gaussian nodes. Also, for $\deg F\le2m$, $$E_m[F(x)/(z-x)]=F(z) E_m[(z-x)^{-1}],$$ by subtracting $(F(x)-F(z))/(z-x)$, which again is integrated exactly. If $F(z)>0$ off the interval and $F$ vanishes on the Gaussian nodes, then $\int F(x)/(1-tx)\,\mathrm d\mu(x)>0$ for $0<|t|<1$: put $z=1/t$, since $z E_m[(z-x)^{-1}]>0$.

# Both node types

Assume $n\ge2$, since for $n=1$ the only weight is the positive mass. Set $P=P_n^{(\alpha,\beta)}$, $Q=P'$, and $\widetilde w=(1-x^2)w$. The polynomials $P,Q$ give the Gaussian nodes for $w,\widetilde w$, respectively. Their roots are simple and interlace. For a node $v$ define $F_v(x)=P(x)Q(x)/(x-v)$. Its degree is $2n-2$. It has positive leading coefficient and all roots in $(-1,1)$, so $F_v(z)>0$ off the interval. Its rule weight is $\int F_v W_u/F_v(v)$. At a $P$-node, $F_v(v)=P'(v)^2>0$; at a $Q$-node, the Jacobi equation gives $$F_v(v)=P(v)P''(v)
   =-\frac{n(n+\alpha+\beta+1)}{1-v^2}\,P(v)^2<0.$$

For $0<u<1$, take symmetric $T,S\in(-1,1)$ with squares distributed as $\mathrm{Beta}(1-u,u)$ and $\mathrm{Beta}(1-u,1+u)$, respectively. Their even moments and the binomial series give $$\mathbb E\frac{1}{1-Tx}=(1-x^2)^{u-1},\qquad
 u x^2\mathbb E\frac{1}{1-Sx}=1-(1-x^2)^u
 \quad (|x|<1).$$ The two series before the factor $u x^2$ have coefficients $(1-u)_k/k!$ and $(1-u)_k/(k+1)!$ at $x^{2k}$, where $(a)_k$ is the rising factorial. The mixed absolute integrals for a bounded polynomial $F$ are bounded by $\int |F|W_u$ for the first identity multiplied by $\widetilde w$ and $u^{-1}\int|F|w$ for the second before the factor $u$. Thus Fubini applies, including near the endpoints.

At a $P$-node, $F_v$ vanishes at every $Q$-node. Apply the Gaussian identity to $\widetilde w$ with $m=n-1$, then the first mixture, to get $\int F_v W_u>0$. At a $Q$-node, both $\int F_v w$ and $\int xF_v w$ vanish by $n$-node Gaussian exactness. For $t\ne0$, $$\frac{x^2}{1-tx}=\frac{1}{t^2}\left(\frac{1}{1-tx}-1-tx\right).$$ The Gaussian identity for $w$ gives $\int F_v(x)x^2/(1-tx)\,w(x)\,\mathrm dx>0$ for $0<|t|<1$, since all $P$-node samples of $F_v$ are zero. The second mixture now gives $\int F_v W_u<0$.

At $u=0$ the $P$-node Gaussian rule already has sufficient exactness. At $u=1$, for a $P$-node subtract from $F_v$ the positive multiple of $Q^2$ having the same leading coefficient. The remainder integrates to zero against $\widetilde w$, since it vanishes on the $Q$-nodes and has degree at most $2n-3$. Thus $\int F_v\widetilde w>0$. For a $Q$-node apply the same argument to $x^2 F_v$ and $P^2$ against $w$; then $\int F_v\widetilde w=-\int x^2F_v w<0$.

# Sharpness

For $u<0$, choose symmetric parameters $\alpha=\beta=a$ with $a>-1$ and $a+u>-1$. At $n=2$ the nodes are $0,\pm r$, where $r^2=1/(2a+3)$. The normalized $W_u$-second moment is $1/(2a+2u+3)$, so the central weight divided by the mass is $1-(2a+3)/(2a+2u+3)<0$.

For $u>1$, take $\beta=b$ large and let $\alpha\downarrow-1$. In variable $t=(1-x)/2$ the degree-two Jacobi polynomial at the limiting parameter has roots $0,R=2/(b+3)$, with derivative root $R/2$, by the degree-two binomial formula. The normalized target law tends to $\mathrm{Beta}(u,b+u+1)$, and $b^2\mathbb E[t(t-R)]\to u(u-1)>0$ as $b\to\infty$, by the first two beta moments. The derivative-node cardinal denominator $(R/2)(R/2-R)$ is negative. Fixing a finite large $b$ and moving $\alpha$ slightly above $-1$ preserves the strict negative weight by continuity of the simple roots and the moments.

# Related Work

The classical Fejér case $\alpha=\beta=-1/2,\ u=1/2$ and numerical evidence for general parameters appear in (Gautschi 1997, 113); Spalević describes the same problem in (Spalević 2014, 54). The proof uses classical Gaussian exactness and Jacobi orthogonality. It does not concern the preceding Askey question about a single set of Jacobi nodes or the separate logistic conjecture.

# AI Usage

OpenAI Dot developed the complementary Gaussian-resolvent and beta-mixture proofs for the two node sets, and derived the two degree-two obstructions to enlarging the exponent range. The argument is analytic and uses no computer certificate.

# AI Reviewers

An independent OpenAI Dot reviewer checked the original formulation and attribution, both Gaussian and mixture sign arguments, and sharpness including strict positivity at $u=1$.





Gautschi, Walter. 1997. “Moments in Quadrature Problems.” *Computers & Mathematics with Applications* 33 (1–2): 105–18. <https://doi.org/10.1016/S0898-1221(96)00223-4>.





Spalević, Miodrag M. 2014. “Interpolation and Approximation.” In *Walter Gautschi, Volume 1: Selected Works with Commentaries*, edited by Claude Brezinski and Ahmed Sameh, 49–56. Birkhäuser. <https://www.cs.purdue.edu/homes/wxg/SelectedWorks/WGvol1.pdf>.




