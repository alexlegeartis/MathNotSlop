# Original question

Let $S_n=X_1+\cdots+X_n$ have i.i.d. increments. The strict ascending ladder heights are the successive strict record values of $S_n$, starting with $S_0=0$. Let $U$ be their renewal measure and $H(x)=U([0,x])$. Wachtel’s equation (10) is the asymptotic $U(\{x\})\sim\alpha\rho H(x)/x$ on the integer lattice. After giving a counterexample below his proposed threshold he wrote:

> “(10) holds for all random walks with $\alpha(1+\rho)>1$.” *Wachtel, p. 411, after Example 4 (Wachtel 2012).*

The paper first appeared online in October 2010 and was published in its journal issue in 2012. The same paragraph anticipates the fixed-interval nonlattice counterpart.

# Strong renewal above the threshold

Let $S_n/c_n\Rightarrow Z$ without centering, in the stable class of Wachtel (Wachtel 2012): two-sided stable limits for $0<\alpha<1$, the symmetric Cauchy limit for $\alpha=1$, and stable limits for $1<\alpha\le2$, including the Gaussian case. Write $\rho=\mathbb P(Z>0)\in(0,1)$. We take $c_n$ increasing, with $c_n$ regularly varying of index $1/\alpha$; replacing a norming sequence by an asymptotically equivalent one is harmless.



**Theorem 1**. *Suppose $\alpha(1+\rho)>1$. If the increments are integer valued and their support generates $\mathbb Z$, then $$U(\{x\})\sim \alpha\rho\,\frac{H(x)}x
 \quad\text{as integers }x\to\infty .$$ If the increments are nonlattice, then for every fixed $h>0$, $$U([x,x+h))\sim h\alpha\rho\,\frac{H(x)}x
 \quad\text{as real }x\to\infty .$$*



Put $\tau=\inf\{n\ge1:S_n\le0\}$, $p_n=\mathbb P(\tau>n)$, and let $A$ be a positive, continuous, increasing asymptotic inverse of $c_n$. Thus $A$ is regularly varying of index $\alpha$. In the lattice case we may first insert independent holds: replace each increment by $B_iX_i$, with independent Bernoulli$(1/2)$ variables $B_i$. The embedded walk has exactly the original strict ladder heights. The new increment law has span one because its support contains zero and generates $\mathbb Z$. The stable limit is unchanged under the new norming $c_{\lfloor n/2\rfloor}$, since the independent binomial number of active steps divided by $n/2$ tends to one in probability. We may therefore apply span-one local limits.

For $x>0$, let $g_n(x)=\mathbb P(S_n\in I_x,\tau>n)$, where $I_x=\{x\}$ in the lattice case and $I_x=[x,x+h)$ otherwise. Write $w=1$ or $w=h$, respectively. A time $n$ is a strict record if and only if every nonempty suffix of its increments has positive sum. Reversing the increments gives $$\tag{1}
 U(I_x)=\sum_{n\ge1}g_n(x).$$ We use the following classical fluctuation estimates. The survival probability $p_n$ is regularly varying of index $\rho-1$. The renewal function is regularly varying of index $\alpha\rho$, and $H(c_n)\sim C_* n p_n$ for some $C_*>0$, also when $\alpha\rho=1$. For the continuous density $f$ of the stable meander at time one, the conditioned local limit is $$\tag{2}
 \frac{c_ng_n(x)}{p_n}=w f(x/c_n)+o(1)$$ uniformly in $x>0$ in the stated cases. In addition, $$g_n(x)\le C\frac{H(x+O(1))}{n c_n}\qquad(x\le c_n-O(1)).$$ Here the bounded shifts may depend on $h$ and on the endpoint convention. These are Vatutin and Wachtel’s Theorems 2 and 4, preprint Lemmas 12 and 19, and (15); see also Wachtel’s (19) in the lattice case (Vatutin and Wachtel 2009; Wachtel 2012). A fixed nonlattice interval reduces to unit length by rescaling. The ordinary local limit theorem also bounds the concentration of $S_n$ in any translate of $I_x$ by $C/c_n$.

## Small times: a bound without local regularity

First, for every $m\ge1$ and all sufficiently large $y$, $$\tag{3}
 \mathbb P(|S_m|\ge y)\le C m/A(y).$$ Write $\phi$ and $\psi$ for the characteristic functions of $X_1$ and $Z$. On $[-2,2]$, $\phi(t/c_n)^n\to\psi(t)$ uniformly. The stable characteristic function has no zeros. Use continuous logarithms vanishing at zero; the logarithm of $\phi(t/c_n)^n/\psi(t)$ tends uniformly to zero. Consequently $n\log\phi(t/c_n)$ is uniformly bounded there. Take $n=\lfloor A(y)\rfloor$ to obtain $\sup_{|t|\le1/y}|1-\phi(t)|\le C/A(y)$. Finally, $1-\sin u/u$ is bounded below by a positive constant when $|u|\ge1$, and $$\mathbb E\bigl[1-\operatorname{sinc}(S_m/y)\bigr]
 =\int_0^1\operatorname{Re}\bigl(1-\phi(t/y)^m\bigr)\,dt
 \le C m/A(y),$$ where $\operatorname{sinc}(0)=1$ and $\operatorname{sinc}(u)=\sin(u)/u$ otherwise. This proves (3).

Next set $L_n(x)=\mathbb P(S_n\ge x,\tau>n)$. We show that, for each fixed $b>0$, $$\tag{4}
 L_n(x)\le C_b n p_n/A(x)\qquad(x\ge b c_n).$$ For $m=\lfloor n/2\rfloor$ and $0<\eta<1$, split at time $m$ and keep survival only up to $m$: $$L_n(x)\le L_m((1-\eta)x)
      +p_m\mathbb P(S_{n-m}\ge\eta x).$$ Choose $\eta$ so small that $1-\eta>2^{-1/\alpha}$ and $2^{-\rho}(1-\eta)^{-\alpha}<1$. For large $n$, $x\ge b c_n$ implies $(1-\eta)x\ge b c_m$. Uniformly over this range, the product $$\frac{m p_m}{n p_n}\,\frac{A(x)}{A((1-\eta)x)}$$ is at most some fixed $r<1$, by regular variation. By (3) the second term is at most $C_1 n p_n/A(x)$. Hence (4) follows by induction with $C_b\ge C_1/(1-r)$; finitely many base $n$ follow from (3), increasing the constant on bounded $x$.

Now split into three consecutive blocks of comparable lengths. If $S_n\in I_x$, one block contributes at least $x/3$. If that block is the first, retain its survival and use (4) for its sum; if it is the second or third, retain survival on the first and use (3) on the large block. In each case there is a remaining independent block with no constraint except the final endpoint. Conditional on the other blocks, its concentration bound contributes $C/c_n$. Thus, using regular variation at each fixed block fraction, $$\tag{5}
 g_n(x)\le C\frac{n p_n}{c_n A(x)}\qquad (x\ge c_n).$$ The cases $n=1,2$ can be bounded directly by (3). The constant in (5) can depend on the increment law and $h$.

## Summing the renewal measure

Let $k=\lfloor A(x)\rfloor$, so $c_k\sim x$. For $0<\delta<1<M$, split (1) into times $n\le\delta k$, $\delta k<n<M k$, and $n\ge M k$. The index of $n p_n/c_n$ is $\rho-1/\alpha>-1$. By (5) and Karamata summation, the contribution from $n\le\delta k$, divided by $kp_k/x$, has $\limsup$ at most $C\delta^{1+\rho-1/\alpha}$. In the last range use $g_n(x)\le C H(x+O(1))/(n c_n)$ and $H(x)\sim C_* kp_k$. Karamata summation bounds its normalized $\limsup$ by $C M^{-1/\alpha}$. In particular there is no exceptional case at $\alpha\rho=1$.

In the middle range, (2) and uniform regular variation give the Riemann integral $$\lim_{x\to\infty}\frac{x}{kp_k}\sum_{\delta k<n<Mk}g_n(x)
   =w\int_\delta^M t^{\rho-1-1/\alpha}f(t^{-1/\alpha})\,dt .$$ As $\delta\downarrow0$ and $M\uparrow\infty$, the outer bounds give a finite limit; it is positive since $f$ is a continuous probability density on $(0,\infty)$. Thus $U(I_x)\sim w C_0 H(x)/x$ for some $C_0>0$. To identify the constant, sum this asymptotic at $x=jw$, $N\le j<2N$. The union is a single interval (or its integer points) and has mass asymptotic to $(2^{\alpha\rho}-1)H(Nw)$. Regular variation makes the sum on the right asymptotic to $C_0H(Nw)\int_1^2 t^{\alpha\rho-1}\,dt$. Endpoint conventions do not affect these asymptotics by monotonicity and regular variation of $H$. Thus $C_0=\alpha\rho$, proving Theorem 1.

# Failure at equality

For each integer $k\ge1$, give $+k$ and $-k$ the same unnormalized mass $$\log(k+1)k^{-5/3}+\sum_{j\ge1:\,k=2^j}\sqrt{j}\,2^{-2j/3}.$$ Normalize by the sum of these finite weights. The first term contributes a tail of order $x^{-2/3}\log x$, asymptotic to a positive constant times that expression. The second contributes $O(x^{-2/3}\sqrt{\log x})$, by summing a geometrically decreasing tail. The walk therefore belongs to the symmetric $2/3$-stable domain, with $A(x)\asymp x^{2/3}/\log x$ and $\rho=1/2$. This is on the boundary $\alpha(1+\rho)=1$.

By the fluctuation identity $$\sum_{n\ge0}p_n z^n
 =\exp\left(\sum_{n\ge1}\mathbb P(S_n>0)\frac{z^n}{n}\right),$$ symmetry bounds every coefficient by that of $(1-z)^{-1/2}$. In particular $p_n=O(n^{-1/2})$ and $H(x)=O(\sqrt{A(x)})$. But at $x=2^j$, already the first step contributes $U(\{2^j\})\ge c\sqrt{j}\,2^{-2j/3}$. It follows that $$\frac{2^j U(\{2^j\})}{H(2^j)}\ge c' j\longrightarrow\infty.$$ By contrast, the smooth symmetric power law with masses proportional to $k^{-5/3}$ satisfies Wachtel’s local condition (6), and its renewal limit holds by his Corollary 3. Thus equality does not give a universal conclusion. This example uses the sparse-mass mechanism of Wachtel’s Example 4, with a different slowly varying tail.

# Related Work

For ladder index $\alpha\rho>1/2$ with $\alpha\rho<1$, the classical result of Garsia and Lamperti already gives strong renewal (Garsia and Lamperti 1963). Wachtel proved it under a local increment bound, and exhibited failures below $\alpha(1+\rho)=1$ (Wachtel 2012). Doney and Jones proved a sharper global conditional tail asymptotic in their stable setting; their finite-interval asymptotic also assumes local regular variation (Doney and Jones 2012). Our local upper bound instead smooths the endpoint with a separate block. Chi proved results for small ladder indices under additional local-excess and small-index conditions (Chi 2015, 2013). Uchiyama obtained relevant stable-index-$>1$ cases in his interval-exit work (Uchiyama 2019). Denisov and Wachtel’s local large-deviation and Green-function results use local regularity for the relevant large-deviation contribution (Denisov and Wachtel 2024). The theorem here concerns the special structure of a ladder process, not general renewals with arbitrary positive increments.

# AI Usage

OpenAI Dot developed the survival-preserving halving estimate, the independent-block localization, and the critical sparse-mass example. It checked the parameter ranges and compared the argument with the cited fluctuation and renewal results.

# AI Reviewers

An independent OpenAI research agent checked the halving and localization arguments, both tail sums and the limiting constant, the original question and nearby literature, and the critical example.





Chi, Zhiyi. 2013. “Integral Criteria for Strong Renewal Theorems with Infinite Mean.” <https://arxiv.org/abs/1312.6089v3>.





———. 2015. “Strong Renewal Theorems with Infinite Mean Beyond Local Large Deviations.” *Annals of Applied Probability* 25: 1513–39. <https://arxiv.org/abs/1505.07622>.





Denisov, Denis, and Vitali Wachtel. 2024. “Green Function for an Asymptotically Stable Random Walk in a Half Space.” *Journal of Theoretical Probability* 37: 1745–86. <https://doi.org/10.1007/s10959-023-01283-4>.





Doney, Ronald A., and Elinor M. Jones. 2012. “Large Deviation Results for Random Walks Conditioned to Stay Positive.” *Electronic Communications in Probability* 17 (38): 1–11. <https://doi.org/10.1214/ECP.v17-2282>.





Garsia, Adriano, and John Lamperti. 1963. “A Discrete Renewal Theorem with Infinite Mean.” *Commentarii Mathematici Helvetici* 37: 221–34.





Uchiyama, Kohei. 2019. “A Note on the Exit Problem from an Interval for Random Walks Oscillating on Z with Infinite Variance.” <https://arxiv.org/abs/1908.00303v1>.





Vatutin, Vladimir A., and Vitali Wachtel. 2009. “Local Probabilities for Random Walks Conditioned to Stay Positive.” *Probability Theory and Related Fields* 143: 177–217. <https://doi.org/10.1007/s00440-007-0124-8>.





Wachtel, Vitali. 2012. “Local Limit Theorem for the Maximum of Asymptotically Stable Random Walks.” *Probability Theory and Related Fields* 152: 407–24. <https://doi.org/10.1007/s00440-010-0326-3>.




