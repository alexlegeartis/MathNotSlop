# Statements and history

For $1\le i\le j\le n$, let $b(i,j)$ be the absolute Möbius number of the poset obtained by retaining the bottom and top and ranks $i,\dots,j$ of the face lattice of the $n$-dimensional crosspolytope. Rank $k$ consists of signed $k$-subsets. Put $M_r=\max_i b(i,i+r)$ for $0\le r\le n-1$.

Readdy [@readdy1992 p. 120, §3] proposed the maximizing interval (Conjecture 3.1), unimodality and the maximizing position of every fixed-length row (3.2), and strict unimodality of $1,M_0,\dots,M_{n-1}$ (3.3). The first conjecture is restated in [@readdy1995 p. 379, Conjecture 4.0.5]. The Added in Proof on p. 380 reports the author's proof for $n\equiv0,2,4\bmod5$ and narrows the remaining residues to two candidates. The proceedings describe 3.2 as almost completed. We make no claim about the contents of the author's unavailable 1993 thesis or about arbitrary sets of ranks.

::: theorem
For $0\le r\le n-1$ the row $b(i,i+r)$ has its peak at $i=\lfloor(2n-2r+1)/3\rfloor$, with one further maximizing position, the next $i$, exactly when $r=0$ and $n\equiv2\bmod3$. The increase and decrease are strict except at that tie. For $0\le r\le n-2$, $$M_{r+1}>M_r\quad\Longleftrightarrow\quad 2n-5r\ge7,$$ and there is strict decrease otherwise. The sequence $1,M_0,\dots,M_{n-1}$ is strictly unimodal for $n\ge2$; at $n=1$ it is $(1,1)$. The unique maximizing nonempty interval is $$\left[\left\lfloor\frac{2n+5}{5}\right\rfloor,
           \left\lfloor\frac{4n+1}{5}\right\rfloor\right],$$ except at $n=2$, where both singleton intervals maximize.
:::

# The interval integral

For allowed ranks $R=\{k_1<\dots<k_t\}$ the flag count is $$\frac{2^{k_t}n!}{(n-k_t)!(k_t-k_{t-1})!\cdots(k_2-k_1)!\,k_1!}.$$ Choose the signed top face and then nested subsets inside it. Take $X_0=0$ and independent uniform $X_1,\dots,X_n$ in $[-1,1]$. The sign and absolute-rank permutation is uniform on the $2^nn!$ signed permutations and preserves comparisons. The number whose descent positions are contained in $\{n-k:k\in R\}$ is the same flag count: the initial increasing block, of length $n-k_t$, must be positive and remaining increasing blocks have arbitrary signs. Flag inclusion--exclusion therefore makes $b(i,j)$ the signed-permutation count with exact descent interval $[n-j,n-i]$.

For $a=n-j-1\ge0$, $b=j-i$, $c=i-1$, the peak and valley have values $x=X_{n-j}\in(0,1)$ and $y=X_{n-i+1}\in(-1,x)$. Integrating the ordered blocks and canceling the density factor $2^{-n}$ yields $$F(a,b,c)=\frac{n!}{a!b!c!}
   \int_{0<x<1,\,-1<y<x}x^a(x-y)^b(1-y)^c\,dx\,dy. \tag{1}$$ For $j=n$ the peak is the sentinel $0$, so instead $$F(-1,b,c)=\frac{n!}{b!c!}\int_{-1}^{0}(-y)^b(1-y)^c\,dy. \tag{2}$$ For exact checks we also use $b(i,j)=2^j\binom nj\binom{j-1}{i-1}-b(i,j-1)$, with $b(i,i-1)=1$. Group the flag inclusion--exclusion terms containing rank $j$ according to their rank-$j$ face. For each such face the remaining factor is the absolute interval Möbius number of the Boolean lower interval on ranks $i,\dots,j-1$. It counts permutations increasing up to position $i$ and then decreasing: choose the $i-1$ entries preceding the maximum.

# Within each row

Fix $r=b$ and $N=n-r-2\ge0$; row $r=n-1$ is the singleton $1$. Set $s=1+x-y$ and $u=x/s$ in (1). After division by $n!/(r!N!)$, $$f_a=\int_0^1 w(u)\binom Na u^a(1-u)^{N-a}\,du,\qquad
 w(u)=\int_1^{\min(1/u,\,2/(1-u))}s^{N+1}(s-1)^r\,ds .$$ Equation (2) gives $f_{-1}=w(0)/(N+1)$. The difference of adjacent binomial kernels is a positive multiple of $-[u^a(1-u)^{N+1-a}]'$. Integration by parts gives the sign of $f_a-f_{a-1}$ as that of $\int_0^1 w'(u)u^a(1-u)^{N+1-a}du$. For $a=0$ the calculation still works because the boundary term is exactly $f_{-1}$. On the two branches substitute $u=1-2/s$ and $u=1/s$, respectively. The integral is $$\begin{aligned}
 &2^{N+1-a}\int_1^2 t^r(t-1)^a\,dt
       -\int_0^2 t^{r+N+1-a}\,dt\\
 &=2^{r+N+1-a}\left(\mathbb E\frac1{a+1+B}
                      -\frac2{r+N+2-a}\right),
 \qquad B\sim{\rm Bin}(r,1/2).
\end{aligned}$$ For $H(a)=(\mathbb E[(a+1+B)^{-1}])^{-1}$, $$a+1+r/2-1/2 < H(a)\le a+1+r/2 ,$$ with equality in the upper bound only for $r=0$. The upper bound is Jensen; for the lower bound, $H'\ge1$ by Cauchy--Schwarz and $H(0)=(r+1)/(2(1-2^{-r-1}))>(r+1)/2$. The difference is positive if $3a<N$, negative if $3a>N$, and at $3a=N$ is positive except for equality when $r=0$. Since $i=N+1-a$, this proves the row statement.

# Between the row maxima

Take the maximizing $a=\lfloor(n-r-2)/3\rfloor$, write $c=2a+s$ where $s\in\{0,1,2\}$, and keep $b=r$. Put $z=x-y$, $y'=1-y=1-x+z$. Weighted expectations below are over $0<x<1,\ 0<z<1+x$. For $r\le n-3$, the next row has either $(a,b+1,c-1)$ if $s>0$, or $(a-1,b+1,c)$ if $s=0$.

#### $s=1,2$.

With weight $x^az^b(y')^{c-1}$, the difference has the sign of $$(c-b-1)\mathbb E z-(b+1)\mathbb E(1-x).$$ It is negative for $c\le b+1$. Otherwise $b\le2a$. At fixed $x$, the $z$ density is an increasing tilt of $z^b$ on $(0,1+x)$, so $\mathbb E[z\mid x]\ge(b+1)(1+x)/(b+2)$. The $x$ marginal is an increasing tilt of $x^a$, since the remaining factor is $\int_{1-x}^{2}(x+y'-1)^b(y')^{c-1}dy'$. Thus $\mathbb E x\ge(a+1)/(a+2)$. The difference is positive by $(c-b-1)(2a+3)>b+2$.

#### $s=0$.

Here $a\ge1$. Under weight $x^{a-1}z^b(y')^{2a}$ the sign is that of $a\mathbb E z-(b+1)\mathbb E x$. With $u=1-x$, $v=2-y'$, $z=2-u-v$, the weight on $0<u<1,\ 0<v<2-u$ is $$W=(1-u)^{a-1}z^b(2-v)^{2a}.$$ The $u$ marginal is a strictly decreasing tilt of $(1-u)^{a-1}$, giving $\mathbb E u<1/(a+1)$. Given $u$, the $v$ density relative to $2\,{\rm Beta}(1,b+2a+1)$ is proportional to $(z/(2-v))^b$ on its support and zero beyond, hence nonincreasing. In particular $\mathbb E v\le2/(b+2a+2)<1/a$. If $b\ge2a$, use $z-2x=u-v\le u$ and $a\mathbb E u<\mathbb E x$ to get a negative sign. If $b\le2a-2$, use $$2a-b-1 -a\mathbb E v +(b+1-a)\mathbb E u>0 .$$ For $b+1\ge a$ this follows since $2a-b-1\ge1$. Otherwise the first term is at least $a+1$ and each of the other terms exceeds $-1$.

For $b=2a-1$ the remaining sign is that of $\mathbb E(u-v)$. Put $A=u(1-u)$ and $C=v(1-v/2)$. The divergence of $Wz(A,-C)$ has zero integral: the normal component vanishes on all four boundary segments. Dividing the interior divergence by $W$ gives $$(b+1)(C-A)+(a+1)z(v-u).$$ Substitution of $b=2a-1$ therefore yields $$(4a+2)\mathbb E(u-v)=(3a+1)\mathbb E u^2-(2a+1)\mathbb E v^2.$$ The previous conditional comparison gives $\mathbb E v^2\le8/((4a+1)(4a+2))$. Substituting $z=(2-u)t$ gives the $u$ marginal proportional to $$(1-u)^{a-1}(2-u)^{2a}\int_0^1t^{2a-1}(u+(2-u)t)^{2a}\,dt .$$ Both the integral and $(2-u)^{2a}/(1-u)^a$ increase with $u$. Thus this is an increasing tilt of $\mathrm{Beta}(1,2a)$ and $\mathbb E u^2\ge2/((2a+1)(2a+2))$. For $a\ge2$, $$\frac{\mathbb E u^2}{\mathbb E v^2}
 \ge\frac{4a+1}{4a+4}>\frac{2a+1}{3a+1};$$ the last inequality is $4a^2-5a-3>0$. For $a=1$ the only case is $n=6$, where the exact recurrence gives $b(3,4)=561<591=b(3,5)$.

The positive cases are exactly $2n-5r\ge7$: substitute $n=r+3a+s+2$ and use the three residue classes modulo $3$. The last row comparison is a decrease: $M_{n-1}=1$ whereas $M_{n-2}>1$ for $n\ge2$. For the latter start with the positive maximum and follow with the remaining values in decreasing order, all positive or with one negative sign. Also $M_0\ge b(1,1)=2n-1>1$ for $n\ge2$. The unique maximizing row is $r=\lfloor(2n-2)/5\rfloor$; its peak position gives the stated endpoints by reducing $n$ modulo $5$. Only $n=2$ gives a global tie.

#### AI Usage.

OpenAI Dot selected the historical questions, developed the signed-permutation integral argument and exact comparisons, and prepared the numerical check and note. The proof is analytic; independent finite checks serve only as diagnostics.

#### AI Reviewers.

A separate OpenAI Dot review checked the primary statements, the integral and sentinel comparison, the critical divergence calculation, and independently replayed the integer recurrence through $n=150$.
