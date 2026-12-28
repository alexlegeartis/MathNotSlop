# The exact time to $L^2$ for random unitary reflections (1994)

Alexey Kravatskiy · 25 December 2026, revised 28 December 2026

Research led by OpenAI Dot. Lean formalization by OpenAI Codex (GPT-6).

[PDF](note.pdf) · [Lean formalization](lean/README.md)

## 1. The question and the answer

On 24 March 1994, Porod and Rosenthal posed the following question. Let $N\ge2$ be an integer, let $a$ be a nonnegative integer with $2a\le N-1$, and let $k$ be a positive integer. The outer sum is over all strictly increasing $N$-tuples $\lambda=(\lambda_1,\ldots,\lambda_N)$ of integers, including negative integers.

> As a function of $N$ and $a$, how large does $k$ need to be so that the sum
>
> $$
> \sum_{\lambda_1<\cdots<\lambda_N}
> \left(\sum_{\substack{1\le j\le N\\ \lambda_j\le a}}
> \frac{(-1)^j\binom{-\lambda_j-a+N-2}{N-2-2a}}
> {\prod_{r=j+1}^N(\lambda_r-\lambda_j)
>  \prod_{r=1}^{j-1}(\lambda_j-\lambda_r)}\right)^{2k}
> \left(\prod_{1\le r<s\le N}(\lambda_s-\lambda_r)\right)^2
> $$
>
> is finite?
>
> [Porod and Rosenthal, prize sheet, p. 1 (1994)](https://probability.ca/jeff/ftpdir/open.pdf#page=1)

We denote the entire inner sum in parentheses by $A_{N,a}(\lambda)$ and the product being squared by $V(\lambda)$. Thus the series to be studied is 

$$
\sum_{\lambda_1<\cdots<\lambda_N}
|A_{N,a}(\lambda)|^{2k}V(\lambda)^2 .\tag{1}
$$

For integer $k$, inserting absolute values does not change the original expression.

At the endpoint $2a=N-1$, the lower index of the binomial coefficient is $-1$. Ordinary binomial coefficients with negative lower index vanish, which makes the series identically zero. The interpretation arising from the companion random-walk problem (explained below) instead replaces the binomial coefficient in the numerator at this endpoint by $1$ when $\lambda_j=a$ and by $0$ otherwise. We state both conventions explicitly.

**Theorem 1**. Suppose $N\ge2$ and $0\le 2a\le N-2$. The series (1) converges if and only if 

$$
k>\max\left\{\frac{N^2}{2(2a+1)},\,N-\frac12\right\}.\tag{2}
$$

The least positive integer $k$ is therefore 

$$
\max\left\{N,1+\left\lfloor\frac{N^2}{4a+2}\right\rfloor\right\}.
$$

The same statement holds when $2a=N-1$ under the nonzero endpoint convention described above. Both in the ordinary range and in the endpoint case under the nonzero convention, the same criterion holds for real $k>0$ in (1). Under the zero endpoint convention, the series converges for every real $k>0$.

For $N=1$ and $a=0$, the nonzero endpoint convention gives just one nonzero term, so the series converges for every real $k>0$. Thus the least positive integer is still $1$, but (2) is restricted to $N\ge2$.

We first prove this result directly, without using the random walk. The connection with the walk will be given in Section 5.

## 2. Divided differences and a uniform estimate

For the rest of the proof, set 

$$
p=2a+1,\qquad d=N-p,\qquad z_j=\lambda_j-a.
$$

The translated integers $z_j$ are still strictly increasing. Write $S=\{z_1,\ldots,z_N\}$. In particular, the restriction $\lambda_j\le a$ in the question is exactly $z_j\le0$, and $V(z)=V(\lambda)=\prod_{1\le i<j\le N}(z_j-z_i)$.

We need the divided difference, which we define for any nonempty finite set $S$ of integers (not necessarily the original $N$-element set). For any function $f:S\to\mathbb R$, put 

$$
\mathcal D_S f=\sum_{z\in S}\frac{f(z)}{\prod_{y\in S\setminus\{z\}}(z-y)}.\tag{3}
$$

For one element this is just $\mathcal D_{\{z\}}f=f(z)$, and for two elements $x,y$ it is the usual difference quotient $(f(x)-f(y))/(x-y)$. Empty products equal one. When a node is removed, the same function is restricted to the smaller set. For every $m\ge0$ define a function on all integers by 

$$
K_0(z)=\mathbf1_{\{z=0\}},\qquad
K_{m+1}(z)=\begin{cases}\binom{m-z}{m},&z\le0,\\0,&z>0\end{cases}.
$$

Here $\mathbf1_E$ denotes the indicator of a condition $E$. Since $d-1=N-2-2a$, these definitions give, for the $N$-element set of translated integers, 

$$
A_{N,a}(\lambda)=(-1)^N\mathcal D_S K_d .\tag{4}
$$

To see the sign, note that $\prod_{r\ne j}(z_j-z_r)$ has $N-j$ negative factors. Formula (4) also applies at $d=0$ under the nonzero endpoint convention.

For an integer $z$, let $R_z=|2z-1|$. In particular, $R_z\ge1$. This is twice the distance from $z$ to $1/2$, the point separating the nonpositive and positive integers.

**Lemma 1**. For every nonempty finite set $S$ of integers, every integer $0\le d\le |S|$, and every subset $T\subseteq S$ of size $|S|-d$, 

$$
|\mathcal D_S K_d|\prod_{z\in T}R_z\le 4^{|S|}2^d .\tag{5}
$$

In particular, when $S$ consists of the $N$ translated integers in the series (1), the bound holds for the $p=N-d$ integers with the largest radii.

*Proof.* Two elementary identities will be used repeatedly. For distinct $i,j\in S$, write $S_j=S\setminus\{j\}$. From (3), by combining the two sums, we obtain 

$$
\begin{aligned}
(i-j)\mathcal D_S f&=\mathcal D_{S_j}f-\mathcal D_{S_i}f,\qquad\text{(6)}\\
\mathcal D_S((c-z)f(z))&=(c-j)\mathcal D_S f-\mathcal D_{S_j}f.\qquad\text{(7)}
\end{aligned}
$$

The second identity holds for any real $c$: subtract $(c-j)\mathcal D_S f$ from its left-hand side and cancel $z-j$ in each remaining term. For a singleton, adopt the convention $\mathcal D_\varnothing f=0$. These identities also imply that $\mathcal D_S f=0$ for any polynomial $f$ of degree less than $|S|-1$: for constants and $|S|\ge2$, use (6) and induction on $|S|$. For the general case, write $f(z)=f(0)-zq(z)$ and use (7) with $c=0$, inducting on degree. For $|S|=1$, only the zero polynomial is at issue.

We prove the desired estimate in three steps.

*Case $d=0$.* If $0\notin S$, then $\mathcal D_S K_0=0$. Otherwise only the term at zero survives, so 

$$
|\mathcal D_S K_0|\prod_{z\in S}R_z
=\prod_{z\in S\setminus\{0\}}\frac{|2z-1|}{|z|}
\le 3^{|S|-1}.
$$

*Case $d=1$.* Here $K_1(z)=\mathbf1_{\{z\le0\}}$, and $T$ omits just one node $j$. We show the slightly stronger bound $4^{|S|-1}$ by induction on $|S|$. The singleton case is immediate. If all nodes are on the same side of $1/2$, then $K_1$ is constant on $S$, and the divided difference vanishes. Otherwise select a node $i\in T$ on the opposite side of $1/2$ from $j$. Then $R_i\le2|i-j|$. Multiplying (6) by the product of the radii in $T$, and taking absolute values, gives 

$$
|\mathcal D_S K_1|\prod_{z\in T}R_z
\le 2\bigl(|\mathcal D_{S_j}K_1|+|\mathcal D_{S_i}K_1|\bigr)
       \prod_{z\in T\setminus\{i\}}R_z.
$$

In either smaller set, $T\setminus\{i\}$ has the required cardinality (one less than that of the smaller set). The induction hypothesis gives the bound $4\cdot4^{|S|-2}=4^{|S|-1}$.

*Induction from $d\ge1$ to $d+1$.* Now let $T$ have $|S|-d-1$ nodes and choose any $j\in S\setminus T$. The binomial identity $dK_{d+1}(z)=(d-z)K_d(z)$, together with (7), gives 

$$
d\mathcal D_S K_{d+1}=(d-j)\mathcal D_S K_d-\mathcal D_{S_j}K_d.
$$

In the first term on the right-hand side, apply the induction hypothesis to $T\cup\{j\}$ in $S$; in the second, apply it to $T$ in $S_j$. Since $|d-j|\le dR_j$ and $d\ge1$, we obtain 

$$
|\mathcal D_S K_{d+1}|\prod_{z\in T}R_z
\le 4^{|S|}2^d+\frac{4^{|S|-1}\cdot 2^d}{d}
\le4^{|S|}2^{d+1}.
$$

This completes the induction. ◻

## 3. Sufficiency of the two inequalities

We now sum the uniform bound. The argument is stated slightly more generally for later use with odd angular exponents.

Fix $N\ge2$, $p\in\{1,\ldots,N\}$, and $u=2k>0$. We want to prove convergence of

$$
\sum_{\lambda_1<\cdots<\lambda_N}|D(S)|^u V(z)^2,
$$

where $S=\{z_1,\ldots,z_N\}$ is obtained from $\lambda$ by a fixed integer shift, so $V(z)=V(\lambda)$, and $D$ is any complex-valued function on $N$-element subsets of $\mathbb Z$. Suppose that for each sufficiently small $\eta>0$, it obeys 

$$
|D(S)|\prod_{z\in T}R_z\le C_\eta\left(\prod_{z\in S}R_z\right)^\eta ,\tag{8}
$$

where $T$ consists of $p$ nodes with the largest radii (ties may be broken arbitrarily) and $C_\eta$ is independent of $S$. Lemma 1 proves this with $\eta=0$ for $D(S)=\mathcal D_S K_d$, so it also holds for every $\eta>0$.

Reorder the nodes by nonincreasing radius: $R_1\ge R_2\ge\cdots\ge R_N$, where the index now refers to radius order, not integer order. For any two integers $z,y$, 

$$
|z-y|\le\frac{R_z+R_y}{2}\le\max(R_z,R_y).
$$

Consequently 

$$
V(z)^2\le\prod_{i=1}^N R_i^{2(N-i)}.
$$

Consequently, each summand in the target series is at most

$$
C_\eta^u\prod_{i=1}^N R_i^{2(N-i)-u\mathbf1_{\{i\le p\}}+u\eta}.
$$

To sum this bound over all tuples, partition the radii into dyadic intervals: let $h_i\ge0$ be the unique integer with $2^{h_i}\le R_i<2^{h_i+1}$. Then $h_1\ge\cdots\ge h_N\ge0$. There are at most $C_N2^{\sum_i h_i}$ tuples with these values, because the number of integer nodes with radius less than $2^{h+1}$ is at most $2^{h+1}+1$. The constant $C_N$ accounts for permutations and depends only on $N$.

For each real exponent $\alpha$, on $[2^{h_i},2^{h_i+1})$, we have $R_i^\alpha\le 2^{\alpha h_i}\max(1,2^\alpha)$. Combining the count and the individual bound, we see that the sum over all tuples is at most a constant depending only on $N,p,u$, and $\eta$ times 

$$
\sum_{h_1\ge\cdots\ge h_N\ge0}
2^{\sum_{i=1}^N[2(N-i)+1-u\mathbf1_{\{i\le p\}}+u\eta]h_i}.\tag{9}
$$

To sum it, put $h_{N+1}=0$ and $g_j=h_j-h_{j+1}\ge0$. The exponent in (9) becomes 

$$
\sum_{j=1}^N\bigl[j(2N-j)-u\min(j,p)+u\eta j\bigr]g_j.
$$

The variables $g_j$ now range independently over the nonnegative integers. The sum is a product of convergent geometric series if each of these coefficients is strictly negative.

For $\eta=0$, this follows from just two strict inequalities: 

$$
u>2N-1,\qquad up>N^2.\tag{10}
$$

Indeed, for $j\le p$, the coefficient is $j(2N-j-u)<0$. For $j>p$, use $j(2N-j)\le N^2$. There are only finitely many coefficients, so they remain negative if $\eta>0$ is chosen sufficiently small, within the range of validity of (8). Thus (1) converges whenever (10) holds. Substituting $u=2k$ and $p=2a+1$ gives (2).

## 4. Necessity and the equality cases

We construct two families of tuples, one for each condition in (10). In both arguments $R$ tends to infinity through positive integers. The constants in these estimates may depend on $N$, $a$, and $k$, but not on $R$.

First suppose $d=m+1\ge1$. For $i=0,\ldots,N-1$, choose one integer $z_{i+1}$ satisfying 

$$
(3i-2)R\le z_{i+1}<(3i-1)R.
$$

Each half-open interval contains exactly $R$ integers, giving $R^N$ increasing tuples with gaps at least $R$ and at most a constant multiple of $R$. Only the first node is negative, so only this node contributes to $\mathcal D_S K_d$; there is no possibility of cancellation. Its numerator is at least $R^m/m!$, and its denominator in absolute value is at most a constant multiple of $R^{N-1}$. Hence 

$$
|\mathcal D_S K_d|\ge c R^{-p},\qquad V(z)^2\ge R^{N(N-1)}
$$

for some $c>0$. The contribution of these $R^N$ tuples to the series is bounded below by a positive constant multiple of $R^{N^2-up}$.

For the second family, fix the first $N-1$ nodes at $0,1,\ldots,N-2$ and choose the last node $z_N$ with $N-1+R\le z_N<N-1+2R$. For every $d\ge0$, only the node $0$ contributes to $\mathcal D_S K_d$, with numerator $1$. Therefore $|\mathcal D_S K_d|\ge c'R^{-1}$ and $V(z)^2\ge c''R^{2(N-1)}$. There are exactly $R$ tuples; their total contribution is at least a positive constant multiple of $R^{2N-1-u}$.

Both families of tuples eventually lie outside every fixed finite set. If a series of nonnegative terms converges, the sum over any sequence of finite index sets eventually disjoint from every fixed finite set must tend to zero. The lower bounds just obtained therefore rule out $up\le N^2$ (for $d\ge1$) and $u\le2N-1$ (for every $d$), including the boundary cases. When $d=0$, we have $p=N$, and the second condition already implies the first since $N\ge2$. This proves Theorem 1.

## 5. The random walk that gives rise to the series

The prize problem is connected to a random walk on the unitary group $U(N)$, described in the companion notes [Porod and Rosenthal, companion notes (1994), pp. 1--2](https://probability.ca/jeff/ftpdir/L2.pdf). A single step is a random conjugate 

$$
U\operatorname{diag}(e^{i\theta},1,\ldots,1)U^*,
$$

where $U$ is Haar-uniform on $U(N)$ and $\theta\in[0,2\pi]$, independently of $U$, has density proportional to $\sin^b(\theta/2)$. Write $\mu_b$ for the law of this step and $\mu_b^{*k}$ for the law of the product of $k$ independent steps. The problem is to find the smallest $k$ for which $\mu_b^{*k}$ has a square-integrable density with respect to Haar probability measure. The companion notes use $a$ for the angular exponent; we call it $b$ to distinguish it from the parameter of the prize series, where $b=2a$.

**Theorem 2**. For every integer $0\le b<N$ and positive integer $k$, 

$$
\mu_b^{*k}\text{ has an }L^2\text{ density}
\quad\Longleftrightarrow\quad
k>\max\left\{\frac{N^2}{2(b+1)},\,N-\frac12\right\}.
$$

For $N=1$, the only allowed value is $b=0$, in which case the one-step law is already Haar measure.

The necessary bound $k\ge N$ has a simple geometric explanation. Each reflection fixes a hyperplane. A product of fewer than $N$ reflections fixes the nonzero intersection of their hyperplanes and hence has eigenvalue 1. This event has Haar measure zero: multiplication of a Haar unitary by an independent uniform scalar phase preserves its law, and only finitely many phases can give that eigenvalue. Thus, for fewer than $N$ reflections, $\mu_b^{*k}$ is singular with respect to Haar measure and has no density.

### From the group to an integer series

Assume $N\ge2$, put $p=b+1$, $d=N-p$, and set 

$$
z_j=\lambda_j-\lceil b/2\rceil,\qquad
\epsilon=\lceil b/2\rceil-b/2.
$$

Here $\epsilon=0$ for even $b$ and $\epsilon=1/2$ for odd $b$. Irreducible representations of $U(N)$ are indexed, in the shifted highest-weight convention, by strictly increasing integer tuples $\lambda$. Denote their characters by $\chi_\lambda$ and their dimensions by $d_\lambda$, to distinguish the latter from the integer $d=N-b-1$.

The Weyl dimension and character formulas, specialized to eigenvalues $(w,1,\ldots,1)$ as in Porod [Porod (1996), §3](https://doi.org/10.1007/BF01247837), give 

$$
\begin{aligned}
d_\lambda&=\frac{V(z)}{\prod_{j=1}^{N-1}j!},\qquad\text{(11)}\\
\frac{\chi_\lambda(w,1,\ldots,1)}{d_\lambda}
&=\frac{(N-1)!}{(w-1)^{N-1}}\sum_{j=1}^N c_j w^{\lambda_j},
& c_j&=\prod_{\ell\ne j}(z_j-z_\ell)^{-1}.
\qquad\text{(12)}
\end{aligned}
$$

The apparent singularity at $w=1$ is removable by continuity of the character. Because $\mu_b$ is invariant under conjugation, Schur's lemma implies that its Fourier transform at each representation is a scalar $r_\lambda$ times the identity matrix. This scalar is the expected normalized character in (12) (or its conjugate, depending on the Fourier convention, which has no effect on its absolute value). The convolution power $\mu_b^{*k}$ has Fourier scalar $r_\lambda^k$. By the Peter--Weyl theorem and the Plancherel identity, the criterion for an $L^2$ density is therefore 

$$
\sum_{\lambda_1<\cdots<\lambda_N} V(z)^2 |r_\lambda|^{2k}<\infty.\tag{13}
$$

In fact, if this sum is finite, the prescribed transforms define an $L^2$ function by Plancherel; uniform density of the linear span of matrix coefficients in $C(U(N))$ and uniqueness in the Riesz representation theorem imply that the corresponding measure equals $\mu_b^{*k}$.

### Computing the angular integral

Set $S=\{z_1,\ldots,z_N\}$. The coefficients $c_j$ in (12) are precisely the reciprocals of the denominators in (3). Since the divided difference annihilates polynomials in $z$ of degree less than $N-1$, the Laurent polynomial $\sum_j c_jw^{z_j}$ has a zero of order at least $N-1$ at $w=1$. Indeed, its $r$th derivative there is $\sum_j c_jz_j(z_j-1)\cdots(z_j-r+1)$. As $d\le N-1$, we may thus define a Laurent polynomial $Q$ by 

$$
\sum_j c_jw^{z_j}=(w-1)^d Q(w),\qquad
Q(w)=\sum_{\ell\in\mathbb Z}h_\ell w^\ell ,\tag{14}
$$

where only finitely many coefficients $h_\ell$ are nonzero.

Using $w=e^{i\theta}$ and $\sin(\theta/2)=(w-1)/(2i e^{i\theta/2})$ in (12), the integrand for $r_\lambda$, up to a nonzero constant depending only on $N$ and $b$, becomes (with continuous extension at the endpoints) 

$$
\sum_{\ell\in\mathbb Z}h_\ell e^{i(\ell+\epsilon)\theta}.
$$

For even $b$, integration over $[0,2\pi]$ gives $2\pi h_0$. For odd $b$, it gives $2i\sum_\ell h_\ell/(\ell+1/2)$.

When $b=2a$, we have $z_j=\lambda_j-a$, which is the translation used in (1). Expanding $(1-w)^{-d}=\sum_{r\ge0}\binom{d+r-1}{d-1}w^r$ on $0<|w|<1$ for $d\ge1$ and substituting into (14), we find that the coefficient of $w^0$ in $Q(w)$ is 

$$
h_0=(-1)^d\sum_{j:z_j\le0}c_j\binom{d-1-z_j}{d-1}
     =(-1)^d\mathcal D_S K_d .
$$

For $d=0$, division is absent, so the coefficient is simply $\sum_{j:z_j=0}c_j$. This is the reason for the nonzero endpoint convention in Theorem 1: selecting the constant coefficient in the angular integral requires an indicator at $z=0$, not a binomial coefficient with negative lower index. As the factor relating $r_\lambda$ and $\mathcal D_S K_d$ does not depend on $\lambda$, the even case of Theorem 2 follows directly from Theorem 1.

For the odd case, write $\Delta f(z)=f(z+1)-f(z)$ for the forward difference of a function on the integers. Comparing the coefficient of $w^s$ after expanding $(w-1)^d$ in (14) gives $\sum_{j:z_j=s}c_j=\sum_{t=0}^d(-1)^{d-t}\binom dt h_{s-t}$. Multiplying by $f(s)$ and summing over $s$ shows that, for any function $f$ on the integers, 

$$
\mathcal D_S f=\sum_{\ell\in\mathbb Z}h_\ell\Delta^d f(\ell).\tag{15}
$$

Thus it suffices to find a function $F_d$ whose $d$th difference is a nonzero scalar multiple of $1/(z+1/2)$, and to analyze the series (13) with $r_\lambda$ replaced by $\mathcal D_S F_d$.

## 6. Odd angular exponents

For $r\ge0$, let $A_r=r+1/2$, and set 

$$
H(z)=\sum_{r\ge0}\left(\frac1{A_r}-\frac1{A_r+|z|}\right),
\qquad P_m(z)=\prod_{h=0}^{m-1}(A_h-z).
$$

The series defining $H(z)$ converges absolutely for every integer $z$. In fact, it telescopes to $\sum_{0\le r<|z|}1/A_r$, from which one checks 

$$
H(z+1)-H(z)=\frac1{z+1/2}
$$

for both negative and nonnegative $z$. Define 

$$
F_0(z)=\frac1{z+1/2},\qquad F_{m+1}(z)=P_m(z)H(z)\quad(m\ge0).
$$

Because $P_{m+1}(z+1)=-(z+1/2)P_m(z)$ and $P_{m+1}(z)=(m+1/2-z)P_m(z)$, any constant $C$ satisfies 

$$
\Delta\big(P_{m+1}(H+C)\big)
=-(m+1)P_m\big(H+C+1/(m+1)\big).
$$

Applying this identity $m$ times reduces $P_m$ to $P_0=1$, with an added constant in $H$. Taking one more difference and using $\Delta H=F_0$ gives $\Delta^{m+1}F_{m+1}=(-1)^m m!F_0$. Hence (15) and the formula for the odd angular integral give the desired relation between $r_\lambda$ and $\mathcal D_S F_d$, up to a nonzero scalar depending only on $N$ and $b$.

### An estimate for the odd case

We prove the analogue of (8) for every nonempty finite set $S$ of integers, every integer $0\le d\le |S|$, and any subset $T\subseteq S$ of size $|S|-d$. Write $M=\prod_{z\in S}R_z$. The desired estimate is

$$
|\mathcal D_S F_d|\prod_{z\in T}R_z\le C_{|S|,d,\eta}M^\eta
$$

for each $0<\eta\le1$, with a constant independent of $S$. In particular, this implies (8) when $|S|=N$. The divided difference of a simple fraction satisfies 

$$
\left|\mathcal D_S\frac1{z+c}\right|=\prod_{z\in S}|z+c|^{-1}\tag{16}
$$

whenever no denominator vanishes. Its signed form is $\mathcal D_S((z+c)^{-1})=(-1)^{|S|-1}\prod_{z\in S}(z+c)^{-1}$, which follows by induction from (6). For $d=0$, use (16) and $R_z\le6|z+1/2|$. This proves the desired estimate with $\eta=0$ and hence for every $\eta>0$, since $M\ge1$.

For $d=1$, $F_1=H$ and $T=S_j$ for some omitted node $j$. Since $S$ is finite and the series for $H$ converges absolutely at every node, the divided difference can be taken term by term. For $0<\eta\le1$ we show, by induction on $|S|$, that 

$$
|\mathcal D_S H|\prod_{z\in S_j}R_z
\le4^{|S|-1}M^\eta\sum_{r\ge0} A_r^{-1-\eta}.
$$

The last sum is finite for $\eta>0$. For a singleton, use $|z|\le R_z$ and $\min(1,x)\le x^\eta$ for $x\ge0$; the $r$th summand of $H(z)$ is bounded by 

$$
A_r^{-1}\min(1,|z|/A_r)\le R_z^\eta A_r^{-1-\eta},
$$

giving the estimate.

If the set has nodes on both sides of $1/2$, choose a node $i\in S_j$ on the opposite side from $j$, and apply (6) as in the $d=1$ proof of Lemma 1, noting that deleting nodes cannot increase $M$ (all radii are at least $1$). If all nodes lie on the same side of $1/2$ and $|S|\ge2$, $|z|=z$ on all of $S$, or $|z|=-z$ on all of $S$. In the divided difference of the $r$th summand of $H$, the constant $1/A_r$ vanishes under $\mathcal D_S$, since $|S|\ge2$. Formula (16) then gives the absolute value $\prod_{z\in S}(A_r+|z|)^{-1}$. Multiply by the radii in $S_j$. The denominator of the omitted node is at least $A_r$, and every other ratio satisfies $R_z/(A_r+|z|)\le2$. At any one node $z\in S_j$, use the stronger bound 

$$
\frac{R_z}{A_r+|z|}
\le\min(2,R_z/A_r)
\le 2M^\eta A_r^{-\eta}.
$$

Summing these bounds completes the induction.

Finally suppose $d=m+1\ge1$ and the bound is known for $F_d$. Since $F_{d+1}(z)=(A_m-z)F_d(z)$, use (7), choosing $j\notin T$ for a set $T$ of size $|S|-d-1$. Apply the bound for $F_d$ to $T\cup\{j\}$ on $S$ and to $T$ on $S_j$; use $|A_m-j|\le(m+2)R_j$. This gives the desired estimate for $F_{d+1}$, with a new constant depending only on $|S|$, $d$, and $\eta$. Consequently, the sufficiency argument of Section 3 applies for odd $b$ with $p=b+1$.

### Sharpness

Let $|S|=N$ and $1\le d=m+1\le N-1$ (so $m\le N-2$; for odd $b\ge1$, we have $m\le N-3$). For nonnegative integer nodes, the simple fractions have the same sign in the divided difference. More precisely, 

$$
(-1)^N\mathcal D_S F_{m+1}
=\sum_{r\ge0}\frac{\prod_{h=0}^{m-1}(A_h+A_r)}
{\prod_{z\in S}(A_r+z)} .\tag{17}
$$

To prove this, insert the series for $H$ into $\mathcal D_S(P_mH)$, which is legitimate by absolute convergence at each of the finitely many nodes. The polynomial term $P_m(z)/A_r$ vanishes under the divided difference, because $m\le N-2$. Divide $P_m(z)$ by $z+A_r$: the divided difference of the polynomial quotient also vanishes, leaving the remainder $P_m(-A_r)$ times the divided difference of $1/(z+A_r)$. The signed form of (16) is $(-1)^{N-1}\prod_{z\in S}(A_r+z)^{-1}$, and there is a minus sign in the definition of $H$. This proves (17).

Take the first family in Section 4, shifting every $z$-coordinate by $2R+1$ so that the nodes are positive (the Vandermonde is unchanged). In (17) keep just the $R$ terms $R\le r<2R$. Each numerator is at least $R^m$, and each denominator is at most a constant multiple of $R^N$. Thus $|\mathcal D_S F_d|\ge cR^{1+m-N}=cR^{-p}$, and the same Vandermonde lower bound applies. The family consists of $R^N$ tuples because translation preserves the cardinality of each half-open interval. Moreover, $z_N\to\infty$ uniformly. Its total contribution is at least a positive constant multiple of $R^{N^2-up}$, which fails to tend to zero unless $up>N^2$. For $d\ge1$, in the second family of Section 4, retaining the single term $r=0$ in (17) gives $|\mathcal D_S F_d|\ge c'R^{-1}$. This gives the necessary condition $u>2N-1$. When $d=0$, formula (16) gives the same lower bound on the second family, and this inequality implies $up>N^2$ because $p=N$ and $N\ge2$. Both conditions are strict, as proved in Section 4. This completes the proof of Theorem 2.

## 7. Related Work

The prize sheet [Porod and Rosenthal (1994)](https://probability.ca/jeff/ftpdir/open.pdf) and the companion notes [Porod and Rosenthal, companion notes (1994), p. 2](https://probability.ca/jeff/ftpdir/L2.pdf) give the lower threshold $(N^2-N+1)/(2(a+1))$. In the ordinary range $0\le2a\le N-2$, consider the ray $(-L,L,2L,\ldots,(N-1)L)$ for integers $L>a$. Only the first node contributes to the inner sum. The numerator in the inner sum has degree $N-2-2a$ in $L$ and the denominator has degree $N-1$. Including the factor $V(\lambda)^2$, the outer summand is of order $L^{N(N-1)-2k(2a+1)}$. Summing along this ray alone therefore gives divergence if $k\le [N(N-1)+1]/[2(2a+1)]$. The companion notes denote the angular exponent by $a$, whereas the prize series uses $a=b/2$ in our notation. This is consistent with a denominator $2(a+1)$ for the angular parameter, but the binomial coefficient in the printed prize series corresponds to angular exponent $2a$, giving denominator $2(2a+1)$. For example, for $N=10$ and $a=1$, the printed lower bound is $91/4=22.75$, whereas Theorem 1 gives convergence already at $k=17$, since $100/6<17$.

Porod [Porod (1995), Theorem 3.1 and §4, Example 2(a)](https://doi.org/10.1007/BF01375829) obtains lower bounds for subgroup averages, including the case of a uniform angle. Her cutoff results [Porod (1996), Remark 1.2 and §3](https://doi.org/10.1007/BF01247837) distinguish the uniform and $b=N-1$ laws. The present question concerns finiteness at fixed $N$. The divided-difference approach uses a special case of the classical product rule (de Boor [de Boor (2005), Corollary 28](https://arxiv.org/abs/math/0502036v1)) but weights the divided difference by the product of the radii over any subset of the prescribed size. Searches through 27 December 2026 found no other proof of the precise convergence criterion. We do not claim that this search is exhaustive.

## Verification

The numerical series criterion (including the equality cases and both endpoint conventions) and the finite-difference identities have been formalized in Lean 4; see the [formalization and theorem list in the MathNotSlop repository (commit 795af62)](https://github.com/alexlegeartis/MathNotSlop/blob/795af628f4f450c556fae8925f999a2fb0606e11/results/probability-and-statistics/porod-rosenthal-unitary-reflection-l2-threshold/lean/README.md). The identification with the random-walk problem in Sections 5 and 6 is proved on paper and is not formalized in Lean.

## AI Usage

OpenAI Dot developed the original Fourier argument. OpenAI Codex (GPT-6) developed the elementary estimates and formalized the series. OpenAI Dot revised the exposition on 28 December 2026.

## AI Reviewers

A separate OpenAI Dot agent checked the revised argument. Further AI reviews suggested technical and language refinements.
