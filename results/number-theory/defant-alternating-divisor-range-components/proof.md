::: slopquestion
For a prescribed positive integer L, determine the real parameters r\>1 for which the closure of the range of the alternating divisor function consists of exactly L disjoint subintervals.
:::

# The complete parameter description

For a positive integer $L$, let $p_L$ be the $L$-th prime and put $R=4p_L+1$, $P=2^{2R+10}$, and $K=R(2R+11)+2$. For $1<r\le R$ write $$\begin{aligned}u_{p,j}&=\log(1+p^{-r})-\log(1-(-p^{-r})^{j+1}),\\
 W_p&=-\log(1-p^{-r}),\\
 T&=\log\zeta(r)+\sum_{p\le P}\log(1-p^{-r}).\end{aligned}$$ For $j<K$, put $a_{p,j}=b_{p,j}=u_{p,j}$. Define $$a_{p,K}=\min(u_{p,K},u_{p,K+1}),\quad
b_{p,K}=\max(u_{p,K},u_{p,K+1}).$$ Order the finite set $V=\{0,\ldots,K\}^{\pi(P)}$ lexicographically. For $v\in V$ let $$a_v=\sum_{p\le P}a_{p,v_p},\qquad
b_v=T+\sum_{p\le P}b_{p,v_p}.$$ Then the exact range closure is $$\overline{s_{-r}(\mathbb N)}=\bigcup_{v\in V}[e^{-b_v},e^{-a_v}].$$ The complete set of parameters with $L$ components is $$E_L=\left\{r\in(1,R):\sum_{v\in V}
 \prod_{w\ne v}{\bf1}\left[
 a_w>a_v\ \text{or}\ (a_w=a_v,\ w>_{\rm lex}v)\
 \text{or}\ b_w<a_v\right]=L\right\}.$$ In particular this is a finite exact classification in explicit analytic inequalities, uniformly for arbitrary $L$, not a claim that every crossing root has been numerically evaluated.

::: proof
*Proof.* The even and odd $u_{p,j}$ approach $\log(1+p^{-r})$ monotonically from opposite sides, lie between zero and $W_p$, and the smallest positive value is $m_p=-\log(1-p^{-r}+p^{-2r})$. By summability of the $W_p$, the logarithmic range closure consists of all sums of independent choices from the compact local digit sets.

For $r\ge R$ and $1\le i\le L$, the tail after $p_i$ is $$T_i=\sum_{q>p_i}W_q<2p_i^{1-r}/(r-1)\le p_i^{-r}/2<m_{p_i}.$$ Every sum using one of the first $i$ positive digits is at least $m_{p_i}$; otherwise it is at most $T_i$. These $L$ gaps are separated by attained points since $m_{p_{i+1}}\le W_{p_{i+1}}\le T_i$. Thus there are at least $L+1$ components.

For $p>P$ and $1<r\le R$, the prime count bound of Rosser--Schoenfeld [@rosser1962] gives $$\sum_{q>p}W_q>\frac35\,\frac{p}{\log p}(2p)^{-r}\ge 2p^{-r}\ge W_p.$$ The bound at $P$ suffices because $p/\log p$ increases. Positive summable weights no greater than their remaining tails have every binary subsum in the interval from zero to their sum, by the greedy residual argument. Hence the prime tail supplies all of $[0,T]$ using only exponents zero and one. The next prime after $P$ is at most $2P$, so $T\ge (2P)^{-R}$. For every $p\le P$, the local values with $j\ge K$ lie between $u_{p,K}$ and $u_{p,K+1}$, whose difference is bounded by $4\cdot2^{-K-1}<(2P)^{-R}$. Adding them to any interval of length at least $T$ therefore gives exactly its translate by the interval $[a_{p,K},b_{p,K}]$: the two extreme translates overlap and all others lie within their union. Induction over the primes proves the asserted finite union. Each connected component begins at the first left endpoint, with ties broken lexicographically, which is not covered by an earlier interval. The displayed sum counts exactly these endpoints. ◻
:::

All left endpoint comparisons extend analytically across $r=1$. Their identity cases can be decided by exponentiation and clearing denominators, obtaining finite exponential polynomials $\sum_d c_d d^{-r}$; distinct bases are linearly independent. The comparisons $b_w-a_v$ are nonidentically zero because the common tail tends to infinity as $r\downarrow1$ and local terms stay bounded. Nonidentical comparisons have only finitely many roots on the remaining compact interval. Thus the finite sorted zero set, together with $1,R$, partitions the domain into cells with constant component count, and each endpoint is evaluated by the same equality-aware formula. Strict signs admit rigorous approximation; no general algorithm deciding equality of arbitrary real input with a crossing root, or guaranteed numerical isolation without multiplicity certificates, is asserted. Sanna's related method for the ordinary generalized divisor function [@sanna2017] is an important predecessor but applies to a different function.

# Exactly two components

Write $\eta_A$ for the connected-range threshold proved in Defant's Theorem 2.8 [@defant2015] and let $\rho$ be the unique root exceeding one of $$\zeta(\rho)(1-2^{-\rho})(1-2^{-\rho}+2^{-2\rho})=1.$$ Then $E_2=(\eta_A,\rho]$, where $2<\rho<2.02$, and throughout this interval $$\overline{s_{-r}(\mathbb N)}
 =[1/\zeta(r),1-3^{-r}+3^{-2r}]
 \cup[1/(\zeta(r)(1-2^{-r})(1-3^{-r})),1].$$ Indeed, for each prime $p$, the ratio $\sum_{q>p}W_q/m_p$ decreases strictly from infinity to zero: logarithmic derivatives of $W_q$ are strictly less than $-\log q$ and that of $m_p$ is at least $-\log p$. For the latter use $m_p\ge x(1-x)$ with $x=p^{-r}<1/2$ and $(1-x+x^2)(1-x)-(1-2x)=x^2(2-x)>0$. The crossings for $p=3,2$ are respectively $\eta_A,\rho$. After $\rho$ both gaps are present, giving at least three components. Up to $\eta_A$, the earlier theorem gives one.

For $1.9\le r\le2.02$ and $p\ge100$, Rosser--Schoenfeld gives the tail condition above. The finite rational certificate below checks it for $5\le p<100$ using $\sum_{p<q\le200}(p/q)^{2.02}>1/(1-p^{-1.9})$. Thus the logarithmic tail beyond prime $3$ is an interval $[0,t]$. Write $a_i=W_i$ and $m_i$ for $i=2,3$ viewed as prime labels. In the claimed parameter interval $t<m_3$ and $a_3-m_3<t$, so adding prime $3$ yields $[0,t]\cup[m_3,t+a_3]$. The certificate gives $a_2-m_2<t$ (split at $1.96$) and $a_2-m_2+t>m_3$. Adding nonzero prime $2$ choices therefore gives $[m_2,t+a_3+a_2]$. Since $m_2>m_3$ and $m_2\le t+a_3$ exactly up to $\rho$, the result is $[0,t]\cup[m_3,\log\zeta(r)]$, including the touching endpoint. At $r=2$ the closure is $[6/\pi^2,73/81]\cup[9/\pi^2,1]$.

#### Exact certificate.

All numerical inequalities used above follow from rational interval arithmetic. The function `pw` verifies both rounded endpoints by integer powers, and the zeta enclosure uses the two integral tail inequalities. Each of $t,m_p,a_p-m_p$ decreases with $r$, so the endpoint comparisons cover the full real ranges.

    from fractions import Fraction as F
    from math import isqrt
    S=10**14; N=3000
    def pw(u,v,r):
        a,b=r.numerator,r.denominator
        x=int(S*(u/v)**float(r))
        A=S**b*u**a; B=v**a
        while x**b*B>A: x-=1
        while (x+1)**b*B<=A: x+=1
        return F(x,S),F(x+1,S)
    def mul(*iv):
        z=(F(1),F(1))
        for a,b in iv: z=(z[0]*a,z[1]*b)
        return z
    def inv(iv): return 1/iv[1],1/iv[0]
    def sub1(iv): return 1-iv[1],1-iv[0]
    def zeta(r):
        z0=z1=F(0)
        for n in range(1,N+1):
            a,b=pw(1,n,r); z0+=a; z1+=b
        return z0+pw(1,N+1,r-1)[0]/(r-1),z1+pw(1,N,r-1)[1]/(r-1)
    def m(p,r):
        a,b=pw(1,p,r)
        return inv((1-b+b*b,1-a+a*a))
    def spread(p,r):
        a,b=pw(1,p,r)
        return 1+a*a/(1-a),1+b*b/(1-b)
    r0=F(19,10); r1=F(49,25); r2=F(101,50)
    t3={}; t2={}
    for r in [r0,r1,F(2),r2]:
        z=zeta(r)
        t2[r]=mul(z,sub1(pw(1,2,r)))
        t3[r]=mul(t2[r],sub1(pw(1,3,r)))
    tests=[(m(3,r0),t3[r0]),(t2[r2],m(2,r2)),(m(2,F(2)),t2[F(2)]),
           (spread(3,r0),t3[r2]),(spread(2,r0),t3[r1]),
           (spread(2,r1),t3[r2]),(m(3,r0),mul(spread(2,r2),t3[r2]))]
    assert all(l[1]<h[0] for l,h in tests)
    primes=[p for p in range(2,201) if all(p%d for d in range(2,isqrt(p)+1))]
    assert all(sum(pw(p,q,r2)[0] for q in primes if q>p)>inv(sub1(pw(1,p,r0)))[1]
               for p in primes if 5<=p<100)

# AI Usage {#ai-usage .unnumbered}

Research led by OpenAI Dot; mathematical derivation and exact rational-arithmetic certificate produced by its research agent. No human peer review or Lean formalization is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent mathematical audit by OpenAI Dot and exact rational certificate replay passed. Prior review distinguished Sanna's ordinary divisor-function method and Defant's previously established connected-range case.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
