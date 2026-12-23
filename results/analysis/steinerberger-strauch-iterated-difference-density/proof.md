# Original question

Strauch (Strauch 2013), Section 1.13, pp. 147–148, attributes to S. Steinerberger (2010) the problem of determining the distributions of iterated absolute differences of a uniformly distributed sequence. After explicitly computing low-order cases, the source conjectures the form $$f_j(x)=g_j'(x)=\frac{2^{2^j+j-1}}{(2^j)!}(x-1)^j p_j(x),
 \qquad p_j\in\mathbb Z[x],$$ and asks what can be said about the polynomials $p_j$. Here $g_j$ denotes the distribution function at level $j$ in the all-combinations ordering. We give an exact recurrence and prove the factorization for every level.



**Theorem 1**. *Put $d_j=2^j-1$. There are integers $b_{j,k}$, strictly positive exactly for $0\le k\le d_j-j$, such that the level-$j$ density on $[0,1]$ is $$f_j(x)=2^{d_j}\sum_{k=0}^{d_j}
 \frac{b_{j,k}}{k!(d_j-k)!}x^k(1-x)^{d_j-k}.$$ In particular $P_j=d_j!f_j/2^{d_j}$ has degree $d_j$, vanishes at $1$ to order exactly $j$, and $P_j=(x-1)^jp_j$ with $p_j\in\mathbb Z[x]$. The polynomial $p_j$ is monic for $j\ge2$.*





*Proof.* At level zero the limiting law is uniform on $[0,1]$. At every successive level we take the absolute difference of two independent copies of the previous limiting law. To see this in the deterministic formulation, let $\mu_N$ denote the empirical distribution of the first $N$ terms of the uniformly distributed sequence. At level $j$, the first complete shell of $N^{2^j}$ configurations has distribution equal to the pushforward of $\mu_N^{\otimes 2^j}$ by the continuous, iterated absolute-difference map. Weak product convergence yields the law of independent uniform leaves. The proportion of the next shell relative to the preceding complete shell tends to zero for fixed $j$, since $(N+1)^{2^j}/N^{2^j}\to1$. Thus intermediate lengths give the same weak limit. The resulting density obeys the convolution recurrence $$f_0(x)=1,\qquad
 f_{j+1}(x)=2\int_0^{1-x}f_j(y)f_j(x+y)\,dy.$$ This follows by symmetry of two independent variables with the same density. Integration of the polynomial yields $g_j$ explicitly.

For the integer recurrence abbreviate $d=d_j$, $D=2d+1$, and $b_k=b_{j,k}$. Start with $b_{0,0}=1$. In the integrand put $z=1-x-y$. For indices $k,l$, the two polynomial factors have monomials $y^k(x+z)^{d-k}$ and $(x+y)^l z^{d-l}$, each with its factorial denominator. Choose $i$ powers of $x$ from the first binomial and $r$ from the second. After merging, write $$h=i+r,\qquad A=k+l-r,\qquad B=2d-k-l-i.$$ In factorial-normalized monomials the coefficient from this merging is $\binom hi\binom Ak\binom B{d-l}$. The beta integral $$\int_0^{1-x}\frac{y^A(1-x-y)^B}{A!B!}\,dy
 =\frac{(1-x)^{A+B+1}}{(A+B+1)!}$$ has $h+A+B+1=D$. Hence $$b_{j+1,h}=
 \sum_{\substack{0\le k,l\le d,\ 0\le i\le d-k\\
                  0\le r\le l,\ i+r=h}}
 b_k b_l\binom hi\binom Ak\binom B{d-l}.$$ All terms are nonnegative integers. If $b_kb_l>0$, the induction hypothesis gives $h\le d-k+l\le2d-j$. Conversely, take $k=0$ and $l=d-j$; the allowed sums $i+r$ give every integer from $0$ to $2d-j$ with positive coefficient. This proves the claimed support by induction. Multiplication by $d!$ shows the normalized $P_j$ has integer ordinary polynomial coefficients. Its zero at $1$ has order exactly $j$ because the last nonzero Bernstein coefficient is at $d_j-j$. Dividing by the monic polynomial $(x-1)^j$ produces integer $p_j$. In fact $(-1)^j p_j$ is positive on $[0,1]$, with nonnegative integer coefficients in the unnormalized Bernstein basis of degree $d_j-j$.

To compute the leading coefficient, extend the polynomial formula for $f_{j+1}$ to $x>1$ and substitute $y=-xu$ in the oriented integral. If $\lambda$ is the leading coefficient of $f_j$ of degree $d$, the coefficient of degree $2d+1$ is $$2(-1)^{d+1}\lambda^2\int_0^1u^d(1-u)^d\,du
 =2(-1)^{d+1}\lambda^2\frac{(d!)^2}{(2d+1)!}.$$ Indeed, after division by $x^{2d+1}$ the integrand converges uniformly on $[0,1]$, and the integration endpoint is $1-1/x$. The leading coefficient $L_j$ of $P_j$ thus satisfies $L_0=1$, $L_{j+1}=(-1)^{d_j+1}L_j^2$. It equals $-1$ at $j=1$ and $+1$ thereafter. This proves the degree and monicity statements. Finally, $2^{d_j}/d_j!$ equals the conjectured normalization $2^{2^j+j-1}/(2^j)!$. ◻



#### Example.

The recurrence gives $p_3(x)=x^4+3x^3-36x^2-116x-132$, the polynomial already printed in the source. It is the general integer recurrence, exact endpoint order and leading coefficients that settle the conjectured pattern.

#### Scope.

The result concerns the all-pairs iteration specified in Section 1.13; it does not concern consecutive differences of the original sequence. Strauch already provides low-order densities and a moment recurrence, which we do not claim as new.

# AI Usage

An OpenAI research agent derived the density and integer Bernstein-coefficient recurrence.

# AI Reviewers

A separate OpenAI agent independently checked the original shell ordering, beta integral, support induction and leading-coefficient calculation.





Strauch, Oto. 2013. “Unsolved Problems.” *Tatra Mountains Mathematical Publications* 56: 109–229. <https://doi.org/10.2478/tmmp-2013-0029>.




