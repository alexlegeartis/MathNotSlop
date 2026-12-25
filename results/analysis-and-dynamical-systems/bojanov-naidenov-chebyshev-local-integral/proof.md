# The original problem

Let $T_n$ be the degree-$n$ Chebyshev polynomial and let $\eta_k=\cos((n-k)\pi/n)$ be its extrema in increasing order. [Naidenov, 2012](https://www.math.bas.bg/mathmod/Proceedings_CTF/CTF-2010/files_CTF-2010/Open_problems.pdf#page=8) (Problem 2, p. 408) records Bojanov's question whether 

$$
\int_{\eta_{k-1}}^{\eta_k}\varphi(|P'(x)|)\,dx
 <\int_{\eta_{k-1}}^{\eta_k}\varphi(|T_n'(x)|)\,dx
$$

 for every real degree-at-most-$n$ polynomial $P\ne\pm T_n$ satisfying $\|P\|_{[-1,1]}\le1$ and every strictly increasing convex $\varphi:[0,\infty)\to\mathbb R$. We give a strict reversal, not merely equality.

# Bounded polynomials from a Blaschke factor

For $0<a<1$ and $z=e^{i\theta}$, the function 

$$
F(z)=z^n\frac{a+z^{-1}}{1+az^{-1}}
$$

 has modulus one. Taking the real part at $x=\cos\theta$ and expanding the geometric series gives a uniformly convergent Chebyshev series. Define its normalized truncation 

$$
P_{n,a}(x)=\frac{aT_n(x)+(1-a^2)\sum_{j=1}^{2n}(-a)^{j-1}T_{|n-j|}(x)}
 {1+e},\qquad e=(1+a)a^{2n}.
$$

 The omitted tail has absolute value at most $(1-a^2)\sum_{j>2n}a^{j-1}=e$. Thus $\|P_{n,a}\|_\infty\le1$ and it has degree at most $n$. The nonzero lower-degree coefficients ensure $P_{n,a}\ne\pm T_n$.

# A rational degree-eleven counterexample

Choose $n=11$, $a=6/11$ and $I=[-\cos(2\pi/11),-\cos(3\pi/11)]$. All coefficients of $P_{11,a}$ are rational. Let $U_j$ denote the Chebyshev polynomials of the second kind. Using $T_k'=kU_{k-1}$, the recurrence $U_0=1$, $U_1=2x$, $U_j=2xU_{j-1}-U_{j-2}$ gives 

$$
P_{11,a}'(-8412/10000)>423/25=16.92 .
$$

 For reproducibility, the five negative roots of $U_{10}$ are bracketed, in order, by the intervals with endpoint numerators 

$$
[-9600,-9500],[-8413,-8412],[-6549,-6548],
 [-4200,-4100],[-1500,-1400]
$$

 over denominator $10000$. Each pair has opposite exact signs, verified by the recurrence. Since $U_{10}$ is even of degree ten and the positive mirrors are disjoint, these isolate the five negative roots. In particular $-8412/10000\in I$.

Rolle's theorem and degree count give a unique zero $y$ of $T_{11}''$ inside $I$. The derivative recurrence $U_j'=2U_{j-1}+2xU_{j-1}'-U_{j-2}'$ gives $U_{10}'(-7621/10000)>0>U_{10}'(-7620/10000)$ and 

$$
|11U_{10}(-7621/10000)|<16893/1000 .
$$

 Hence $y$ lies in that bracket. The third derivative is the polynomial 

$$
T_{11}'''(x)=1013760x^8-1419264x^6+591360x^4-73920x^2+1320 .
$$

 Its absolute value on $[-1,1]$ is bounded even by the crude coefficient sum $3099624$. Taylor's theorem at $y$, where $T_{11}''(y)=0$, then gives 

$$
\|T_{11}'\|_{\infty,I}=|T_{11}'(y)|
 <16.893+\frac{3099624}{2\cdot10^8}<16.92.
$$

 All comparisons were independently replayed using exact rational arithmetic. Thus $\|P_{11,a}'\|_{\infty,I}>\|T_{11}'\|_{\infty,I}$. For a continuous function on a nondegenerate interval, its $L^p$ norm tends to its supremum norm as $p\to\infty$; consequently for some $p>1$ the original integral inequality is strictly reversed by $\varphi(t)=t^p$.

# Counterexamples in all large degrees

Set $c=2\pi$, $a_n=1-c/n$, and $I_n=[-\cos(c/n),-\cos((c+\pi)/n)]$. Write $x=-\cos(s/n)$ with $s\in[c,c+\pi]$, $z=-e^{-is/n}$. Uniformly in $C^1$ on this compact $s$-interval, Taylor expansion gives 

$$
(-1)^n F(z)=e^{-is}\frac{a_n-e^{is/n}}{1-a_ne^{is/n}}
 \longrightarrow -e^{-is}\frac{c+is}{c-is}.
$$

 Its real part is $-\cos(s-2\arctan(s/c))$. At $s=c$ the absolute derivative equals $1-1/c$. Since $dx/ds=\sin(s/n)/n$, the scaled endpoint slope of the untruncated real part tends to $A=(1-1/c)/c$.

The $s$-derivative of the omitted tail is bounded by 

$$
(1-a_n^2)\sum_{j>2n}a_n^{j-1}(j-n)/n
 =e_n\left(\frac{n+1}{n}+\frac{a_n}{n(1-a_n)}\right),
$$

 where $e_n=(1+a_n)a_n^{2n}\to E=2e^{-2c}$. Here $e^{-2c}$ denotes the exponential, not the truncation bound. After normalization this shows 

$$
\liminf_n n^{-2}|P_{n,a_n}'(-\cos(c/n))|
 \ge\frac{A-E(1+1/c)/c}{1+E}\ge A-2E/c.
$$

 In contrast, the exact Chebyshev derivative formula gives uniform convergence 

$$
n^{-2}\|T_n'\|_{\infty,I_n}
 \longrightarrow\max_{0\le u\le\pi}\frac{\sin u}{c+u}
 \le\frac1{c+4/3}.
$$

 For the bound, on $u\le d=4/3$ the quotient is increasing because its derivative numerator is at least $c\cos d-1>0$. The latter follows from $c>6$ and the alternating Taylor estimate $\cos(4/3)>1/6$. On $u\ge d$ use $\sin u\le1$. Finally 

$$
A-\frac1{c+4/3}=\frac{c-4}{3c^2(c+4/3)}>2/1225,\qquad
 2E/c<1/6144,
$$

 using $6<c<7$ and $\exp(1)>2$. Thus the scaled derivative gap is strictly positive in every sufficiently large degree. The same $L^p$ argument refutes the integral inequality in all these degrees, with $p$ allowed to depend on $n$. [Zavalani, 2026](https://arxiv.org/abs/2606.23020) proved the quartic second-derivative case of the distinct global Problem 1. We make no claim for that or Bojanov's other problems; the classical Chebyshev and Blaschke identities and the recorded global inequalities are prior.

# AI Usage

OpenAI Dot developed the bounded-polynomial construction and checked the original problem and related literature.

# AI Reviewers

An independent OpenAI Dot review checked the exact rational recurrences, root isolation, coefficient bound and asymptotic gap, and the primary statement. No external peer review or formal kernel verification is claimed.
