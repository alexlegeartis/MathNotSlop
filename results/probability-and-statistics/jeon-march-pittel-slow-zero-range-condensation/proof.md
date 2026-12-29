# Condensation for slowly vanishing regular zero-range rates (2000)

Alexey Kravatskiy

## The allocation model and the question

Let $g:[0,\infty)\to(0,\infty)$ equal 1 on $[0,1]$, decrease to zero, and be twice continuously differentiable for $x>1$. Suppose
$$
 r(x)=-xg'(x)/g(x)\quad\text{is bounded and nonincreasing},\qquad
 s(x)=xr'(x)/r(x)\longrightarrow0.
$$
Write $r_\infty=\lim_{x\to\infty}r(x)$. These are conditions 1–3 of Jeon, March and Pittel [Jeon, March and Pittel (2000), Section 3, p. 1177](https://doi.org/10.1214/aop/1019160330). Their Theorem 4 proves concentration under the additional condition
$$
 r(x)\sqrt{\log x}-\log\log x\longrightarrow+\infty .
$$
They ask in Question 2, p. 1192, whether the mass outside the largest site may fail to concentrate around $ng(n)$, or have a limiting distribution with several pronounced peaks, when $r(x)\sqrt{\log x}$ does not diverge. In the regular-rate model of their Section 3 the latter hypothesis forces $r_\infty=0$. We remove the fourth condition entirely for $r_\infty<1$. The theorem does not address irregular decreasing rates outside conditions 2 and 3.

For the stationary allocation $\eta=(\eta_1,\dots,\eta_n)$ of $n$ particles at $n$ sites, define
$$
 \mathbb{P}_n(\eta)=Z_n^{-1}\prod_{i=1}^{n}w(\eta_i),
 \qquad \eta_i\in\mathbb Z_{\ge0},\quad \sum_i\eta_i=n,\qquad
 w(0)=1,\quad w(k)=\frac{1}{\prod_{j=1}^k g(j)}.
$$
Set $M_n=n-\max_i\eta_i$, the population outside a largest site. This is $n-Z_n^*$ in [Jeon, March and Pittel (2000)](https://doi.org/10.1214/aop/1019160330).

## Main theorem

Assume (1)–(3) and $r_\infty<1$. (In Q2's regime $r_\infty=0$ necessarily.) Define $L=L_n=\lfloor\sqrt n\rfloor$ and the finite generating function and normalized law
$$
 G_n(z)=\sum_{k=0}^L w(k)z^k,\qquad
 q_{n,z}(k)=\frac{w(k)z^k}{G_n(z)}\quad (0\le k\le L).
$$
Let $\mu_n(z)=\sum kq_{n,z}(k)$. For all sufficiently large $n$, there is a unique $m_n\in[0,2ng(n)]$ solving
$$
 m_n=(n-1)\mu_n(g(n-m_n)),\qquad \zeta_n=g(n-m_n).
$$
The following hold:
1. With probability $1-o(n^{-A})$ for each fixed $A>0$, there is exactly one site with occupancy $>L$, and $M_n\le Cng(n)$ for some fixed $C$.
2. Delete a largest site (ties may be broken by smallest index) and list the remaining coordinates in their original order. Their joint law differs in total variation by $o(1)$ from the product $q_{n,\zeta_n}^{\otimes(n-1)}$.
3. $\zeta_n/g(n)\to1$, $m_n\sim ng(n)$, and
$$
 \frac{M_n-m_n}{\sqrt{ng(n)}}\ \Rightarrow\ N(0,1).
$$
All fixed absolute moments of these scaled deviations converge; in particular, $EM_n=m_n+o(\sqrt{ng(n)})$, $\operatorname{Var} M_n\sim ng(n)$.
4. More precisely,
$$
 m_n=ng(n)+\left(r_\infty+\frac{2}{g(2)}-1\right)ng(n)^2
            +o(ng(n)^2).
$$
Consequently $M_n/(ng(n))\to1$ in probability with no extra lower bound on the speed of $g$; every nondegenerate affine distributional limit of $M_n$ is Gaussian (not a multiple-peak limiting law). Finite-$n$ unimodality of the integer pmf is not asserted. Under (1)–(3), the exact center $ng(n)$ gives a standard normal limit at the natural scale $\sqrt{ng(n)}$ if and only if $ng(n)^3\to0$. An asymptotic mean equivalent to $ng(n)$, rather than exact centering by it, is always valid. Thus in Q1 the Gaussian assertion with asymptotically equivalent mean is affirmative; the literal fixed center is not necessarily correct. The failure of the literal center for factorial rates already follows from [Janson, Jonsson and Stefánsson (2011)](https://arxiv.org/abs/1104.2810), as explained below.

## Uniform elementary estimates

Write $g_n=g(n)$, $r_n=r(n)$, and $N_n=ng_n$. Conditions (1)–(3) imply $r(x)>0$ for $x>1$: a zero would, by monotonicity and nonnegativity, force all subsequent rates $r$ to be zero, contradicting $g\downarrow0$. For any $\epsilon>0$ and all sufficiently large $v\ge u$, integrate $-\epsilon\le s(t)\le0$ to get
$$
 (v/u)^{-\epsilon}\le \frac{r(v)}{r(u)}\le1.
\tag{3.1}
$$
In particular $r(n)\ge c_\epsilon n^{-\epsilon}$, and $r(an)/r(n)\to1$ for each fixed $a>0$. Integration of $r(t)/t$ gives $g_n=n^{-r_\infty+o(1)}$, so $N_n=n^{1-r_\infty+o(1)}\to\infty$ polynomially. All constants in what follows may depend on the fixed rate function.

Use the geometric mean
$$
 z_n=\left(\prod_{j=1}^n g(j)\right)^{1/n},
 \quad A_n=\log(z_n/g_n)=\frac{J}{n}+\frac1n\int_1^n\frac{\lfloor t\rfloor}{t} r(t)\,dt,
\tag{3.2}
$$
where $J=\log(1/g(1+))$, zero under the continuous normalization of [Jeon, March and Pittel (2000)](https://doi.org/10.1214/aop/1019160330). Bounded $r$ near 1 ensures a strictly positive right limit, and $J/n=o(r_n)$. Formula (3.2) follows by integrating each $\log(g(j)/g(n))$. Moreover $A_n\sim r_n$. To see this, divide the integral by $r_n$, scale $t=nu$, and apply dominated convergence on $nu\ge K$ using (3.1), with a fixed $\epsilon<1$. The portion $t<K$ is $O((nr_n)^{-1})=o(1)$, and the factor $\lfloor t\rfloor/t$ tends to one for any fixed $u>0$. Thus $z_n/g_n=e^{A_n}$ is bounded above and below by positive constants, and $z_n\to0$. Also $w(n)z_n^n=1$. Because $g$ decreases, the consecutive differences of $\log(w(k)z_n^k)$ are increasing; discrete convexity and the endpoint values at $k=0,n$ show
$$
 w(k)z_n^k\le1 \quad (0\le k\le n).
\tag{3.3}
$$

Set $\delta_n=\tfrac14r_n\log(n/L)$, $z_n'=z_n e^{\delta_n}$. Since $\log(1/g_n)\ge r_n\log n$, we have
$\log z_n'\le-\frac34\log(1/g_n)+A_n\to-\infty$, so $z_n'\to0$.
For $1\le k\le L$, let $I(k,n)=\int_k^n r(t)\,dt/t$. We have $I(k,n)\ge4\delta_n$; hence
$$
 \log g(k)-\log z_n'
 \ge \tfrac34 I(k,n)-A_n
 \ge \tfrac34 I(k,n)-2r_n.
\tag{3.4}
$$
Choose a fixed large $b>1$, for example $\log b=16$. For all sufficiently large $k$ and $k\le L$, $bk\le n$, and (3.1), or the uniform limit of $|s|$, gives $r(bk)\ge r(k)/2$. Thus $I(k,n)\ge8r(k)$, and the final right side of (3.4) is at least $r(k)$. Consequently, for every $0<z\le z_n'$, all large enough $n$, and $K\le k\le L$ for a fixed sufficiently large integer $K$,
$$
 \frac{w(k)z^k}{w(k-1)z^{k-1}}=\frac z{g(k)}
 \le e^{-r(k)}.
\tag{3.5}
$$
From (3.1), $r(k)\ge c/\sqrt k$ for $k\ge K$. For each fixed nonnegative integer $d$ and $p\ge0$, take $K>d$; the finitely many terms $w(k)z^{k-d}$ for $d\le k\le K$ are bounded uniformly for $z\le z_n'\le1$. Iterating (3.5), the remaining terms, multiplied by $k^p$, are bounded by $C k^p e^{-c'\sqrt{k}}$, a summable envelope. In particular for each fixed $p$,
$$
 \sum_{k=3}^{L}k^p w(k)z^k=O(z^3)
\tag{3.6}
$$
uniformly on $0<z\le z_n'$. Since $w(1)=1,w(2)=1/g(2)$, this proves
$$
 G_n(z)=1+z+w(2)z^2+O(z^3),\quad
 \mu_n(z)=z+(2w(2)-1)z^2+O(z^3).
\tag{3.7}
$$
For $T\sim q_{n,z}$, uniformly in the same range,
$\operatorname{Var}T=z+O(z^2)$ and $E|T-ET|^3=O(z)$.
These follow by applying (3.6) to moments of order 1,2,3 (for the centered third absolute moment use $|a-b|^3\le4(|a|^3+|b|^3)$). Also $d\log G_n(z)/d\log z=\mu_n(z)$ and $d\mu_n(z)/d\log z=\operatorname{Var}_{q_{n,z}}T$, by differentiating finite sums.

## Localization of the largest cluster

The canonical weights can be tilted by any common $z>0$ because the total occupancy is fixed at $n$. In this section use $z=z_n$ and denote the tilted normalizing sum by $D_n$.

First suppose there are at least two occupancies $a\ge b>L$. Select the two largest, breaking ties deterministically by their indices, and merge their mass to the site previously with occupancy $a$, leaving the other site empty. The ratio of image weight to preimage weight is
$$
 \frac{w(a+b)}{w(a)w(b)}
 =\prod_{j=1}^b \frac{g(j)}{g(a+j)}
 \ge\exp\left((\log 2)\,b r_n\right).
$$
Indeed $a+j\le n$, $a\ge b\ge j$, and integrating $r(t)/t\ge r_n/t$ over $[j,a+j]$ gives the bound on each factor. An image has at most $n^3$ preimages, by choosing two site labels and the integer split. Sum tilted weights to find
$$
 \mathbb P_n(\text{at least two sites}>L)\le n^3e^{-(\log2) L r_n}.
\tag{4.1}
$$
By (3.1) this is smaller than every inverse power of $n$.

If there is no occupancy $>L$, the total tilted weight of such configurations is at most
$$
 e^{-n\delta_n}G_n(z_n')^n.
\tag{4.2}
$$
To compare with $D_n$, use all configurations with a single chosen large site and the $n-1$ smaller sites having total $S\le 2nz_n$, each individually $\le L$. Here $S$ has the independent product law $q_{n,z_n}^{\otimes(n-1)}$. Its mean is $nz_n(1+o(1))$, variance $O(nz_n)$ by (3.7), and $nz_n\to\infty$; Chebyshev gives probability at least $1/2$ of $S\le2nz_n$ for large $n$. On this event the remaining site of size $n-S>L$ is unique. Its extra tilted weight is
$$
 w(n-S)z_n^{n-S}
 =\prod_{j=n-S+1}^n \frac{g(j)}{z_n}
 \ge e^{-A_n S}\ge e^{-4nz_n r_n}.
$$
Summing yields
$$
 D_n\ge \tfrac12 n G_n(z_n)^{n-1}e^{-4nz_n r_n}.
\tag{4.3}
$$
By (3.7),
$$
 \log G_n(z_n')-\log G_n(z_n)
 =\int_0^{\delta_n}\mu_n(z_n e^t)\,dt
 =O(\delta_n z_n')=o(\delta_n).
$$
Also $z_n r_n=o(\delta_n)$. Hence (4.2)/(4.3) is bounded by $\exp(-c n\delta_n)$ for large $n$ and some constant $c>0$, again smaller than every inverse power.

Finally the total tilted weight with one giant and $M_n>CN_n$ is at most $nG_n(z_n)^{n-1}\mathbb P(S>CN_n)$, by (3.3). Put $h_n=\min(\delta_n,1)$. A centered or uncentered product MGF bound follows from (3.7) and the finite fugacity derivative: for $0\le t\le h_n$, $\mu_n(z_ne^t)\le K z_n$ with a fixed $K$. Thus
$$
 \mathbb P(S>CN_n)\le \exp\big(-h_n CN_n+K nz_n h_n\big).
$$
Since $z_n/g_n$ is bounded and $r_n/h_n$ is bounded (it equals $4/\log(n/L)$ if $h_n=\delta_n$, and is otherwise $r_n$), choose a constant $C>3$ large enough to dominate both $K z_n/g_n$ and $4z_n r_n/(g_n h_n)$. Then after division by (4.3) the probability is bounded by $2e^{-c' N_n h_n}$ for fixed $c'>0$. Both $N_n=n^{1-r_\infty+o(1)}$ and $r_n\ge c_\epsilon n^{-\epsilon}$ show that $N_n h_n$ grows at least as a positive power, and that $h_n\sqrt{N_n}\to\infty$. Combining these bounds, define
$$
 E_n=\{\text{exactly one site}>L,\quad M_n\le CN_n\}.
$$
Then $\mathbb P_n(E_n^c)=o(n^{-A})$ for every fixed $A>0$, as claimed. Note that this proof remains effective even for $r_n\sqrt{\log n}\to0$; it does not require $r_n\log n\to\infty$.

## Self-consistent tilt and centering

For $0\le m\le 2N_n$, $n-m\ge n/2$ eventually. By (3.1),
$$
 0\le\log\frac{g(n-m)}{g_n}
 \le O\left(\frac{m r_n}n\right)=O(g_n r_n).
\tag{5.1}
$$
Since $A_n\sim r_n$, (5.1) implies $g(n-m)\le z_n$ for large $n$. Define the continuous map $F_n:[0,2N_n]\to\mathbb R$ by $F_n(m)=(n-1)\mu_n(g(n-m))$. Uniformly on the interval $F_n(m)/N_n\to1$, using (3.7), (5.1). Therefore a solution of $F_n(m)=m$ exists by the intermediate value theorem. Its uniqueness follows from
$$
 F_n'(m)= (n-1)\operatorname{Var}_{q_{n,g(n-m)}}T\,
            \frac{r(n-m)}{n-m}
         =O(g_n r_n)=o(1).
$$
In particular $m_n\sim N_n$, $\zeta_n/g_n\to 1$. By integrating $r(t)/t$ on $[n-m_n,n]$ and its uniform ratio there to $r_n/n$,
$$
 \log(\zeta_n/g_n)=r_n g_n(1+o(1)),
 \qquad \zeta_n=g_n+r_n g_n^2+o(g_n^2).
\tag{5.2}
$$
Using (3.7) in the defining equation and $g_n=o(ng_n^2)$ since $ng_n\to\infty$, gives the announced expansion
$$
 m_n=ng_n+(r_\infty+2w(2)-1)ng_n^2+o(ng_n^2).
\tag{5.3}
$$

## Product approximation and Gaussian fluctuations

Let $Q_n=q_{n,\zeta_n}^{\otimes(n-1)}$ and $S$ its coordinate sum; $W=S-m_n$. Then $E_{Q_n}S=m_n$, $\operatorname{Var}_{Q_n}S\sim N_n$. The uniform third absolute central moment bound from (3.7) makes the Lyapunov ratio $O(N_n^{-1/2})\to0$, proving $W/\sqrt{N_n}\Rightarrow N(0,1)$.

For absolute $t\le h_n$, $\zeta_n e^t\le z_n'$ and $\zeta_n e^t\le e\zeta_n$; under this tilt the one-site variance is $O(g_n)$. The second derivative of the logarithm of the centered sum MGF is therefore $O(N_n)$. Taylor integration about zero gives
$$
 E_{Q_n} e^{tW}\le e^{K N_n t^2}\quad(|t|\le h_n)
$$
for a fixed $K>0$. Choosing $t=\min(h_n,y/(2KN_n))$ for the positive deviation and the opposite sign for the negative deviation yields constants $c>0$ such that
$$
 Q_n(|W|\ge y)\le 2\exp[-c \min(y^2/N_n,h_n y)]\qquad (y\ge0).
\tag{6.1}
$$
In particular the scaled absolute moments under $Q_n$ are uniformly integrable for every fixed order.

Under the actual allocation law conditioned on $E_n$, the ordered vector with its giant deleted is absolutely continuous with respect to $Q_n$, and its density is proportional to
$$
 1_{\{S\le CN_n\}} B_n(S),\qquad
 B_n(m):=w(n-m)\zeta_n^{n-m}.
\tag{6.2}
$$
This follows by summing the canonical tilted weights over all $n$ possible positions of the giant: because $CN_n=o(n)$, for a small-site vector with coordinates $\le L$ and $S\le CN_n$, the giant is $n-S>L$; each placement gives the same product times $B_n(S)$. Ties and configurations without a unique giant are excluded by $E_n$.

For integer $m< CN_n$,
$$
 \log B_n(m+1)-\log B_n(m)=\log g(n-m)-\log\zeta_n .
\tag{6.3}
$$
As a function of real $m$, the right side is increasing, zero at $m_n$, and has derivative $r(n-m)/(n-m)\le K_1r_n/n$ uniformly on the interval. This follows from (3.1) and $CN_n=o(n)$. Thus if $m_0=\lceil m_n\rceil$ (either adjacent integer may minimize when the difference vanishes), summing (6.3) bounds
$$
 0\le \log\frac{B_n(m)}{B_n(m_0)}
 \le K_2 \frac{r_n}n(|m-m_n|+1)^2\qquad(0\le m\le CN_n).
\tag{6.4}
$$
Put $R_n=1_{\{S\le CN_n\}}B_n(S)/B_n(m_0)$. For each fixed $H>0$, when $|W|\le H\sqrt{N_n}$, this indicator is one eventually, and (6.4) shows $R_n=1+o(1)$ uniformly, because $r_n g_n\to0$.

For rigorous tail control, consider dyadic bands $y\le |W|<2y$ with $y=2^j H\sqrt{N_n}$, $H\ge1$. On $\{S\le CN_n\}$ there are no such values unless $y\le C_1N_n$ for a fixed $C_1$ (because $S\ge0$ and $m_n\sim N_n$). On each nonempty band, (6.4) is at most $K_2r_n(2y+1)^2/n$. For $y\ge\sqrt{N_n}\to\infty$, its ratio to $y^2/N_n$ is $O(r_n g_n)\to0$, and its ratio to $h_n y$ is at most $O(r_n g_n/h_n)\to0$, since $r_n/h_n$ is bounded. Hence for all sufficiently large $n$, uniformly on these bands,
$$
 E_{Q_n}[R_n 1_{\{y\le |W|<2y\}}]
 \le 2 \exp[-(c/2)\min(y^2/N_n,h_n y)].
\tag{6.5}
$$
The same estimate holds, with the factor $(2y/\sqrt{N_n})^p$, for the normalized absolute moment of order $p\ge0$ restricted to this band. Since $h_n\sqrt{N_n}\to\infty$, the right side of the resulting series is bounded for large $n$ by
$$
 2\sum_{j\ge0}(2^{j+1}H)^p e^{-(c/2)2^jH},
$$
which tends to zero as $H\to\infty$, for every fixed $p$.

It follows that $E_{Q_n}R_n\to1$, $E_{Q_n}|R_n-1|\to0$, by the central uniform bound and the tail truncations from (6.1), (6.5). The exact density in (6.2) is $R_n/E_{Q_n}R_n$, so its total variation distance from $Q_n$ tends to zero. Since $\mathbb P_n(E_n^c)\to0$, deleting a largest site unconditionally has the same TV comparison. In addition the bounds prove uniform integrability of each fixed power of $|W|/\sqrt{N_n}$ for the conditional actual law. Off $E_n$, $|M_n-m_n|\le 2n$ for large $n$; its contribution to any fixed scaled absolute moment vanishes by the superpolynomial probability bound. Combining TV convergence with this UI gives the CLT and all fixed absolute moment statements for $M_n$. The first signed moment and second moment give the assertions about $EM_n$ and variance.

By the convergence-of-types theorem, the proved Gaussian limit at center $m_n$ and scale $\sqrt{N_n}$ forces any nondegenerate affine weak limit to be Gaussian. This excludes the multiple-peak limiting-law scenario, without asserting finite-sample unimodality.

Finally $g(2)\le1$, so $r_\infty+2/g(2)-1>0$. Equation (5.3) shows
$$
 \frac{m_n-N_n}{\sqrt{N_n}}
   \sim (r_\infty+2/g(2)-1)\sqrt{n g_n^3}.
$$
Together with the CLT, this gives the exact criterion for the literal center $N_n$ and a standard normal at its natural scale. In particular $g(k)=k^{-\alpha}$ with $0<\alpha<1/3$ satisfies even (4), but $(M_n-N_n)/\sqrt{N_n}\to+\infty$ in probability. No alternate positive deterministic scaling centered at $N_n$ could give a nondegenerate centered Gaussian in that example. The asymptotic-mean interpretation is nevertheless always correct. For sufficiently slow regular rates (for instance $g(x)=(1+\log x)^{-b}$ with $b>0$ on $x>1$), the centering correction can be much larger than the Gaussian fluctuation, yet still $o(N_n)$. This specific logarithmic example satisfies (1)–(3), violates (4), and has $r_n\sqrt{\log n}\to0$.

## The largest occupation outside the condensate

Let $K_n$ be the second-largest of the $n$ occupations, counting multiplicity. For a variable $T_n$ with law $q_{n,\zeta_n}$, write $p_n(k)=\mathbb P(T_n>k)$. Removing a largest occupation leaves maximum $K_n$, also in case of ties. By the total variation assertion of the theorem,
$$
 \sup_{k\in\mathbb Z}\left|\mathbb P_n(K_n\le k)-(1-p_n(k))^{n-1}\right|=o(1).
$$
For $g(x)=(1+\log x)^{-b}$ with $b>0$, this implies
$$
 \frac{K_n}{\log n/(b\log\log n)}\ \xrightarrow{\mathbb P}\ 1.
$$
Indeed, set $k=\lfloor a\log n/(b\log\log n)\rfloor$, for fixed $a>0$. Since $\zeta_n\sim g(n)$, $\log\zeta_n=-b\log\log n+o(1)$. Also $\log w(k)=O(k\log\log k)=o(\log n)$ and $\log G_n(\zeta_n)=O(\zeta_n)$. Thus $q_{n,\zeta_n}(k)=n^{-a+o(1)}$. By iterating (3.5) and using $r(j)\ge c/\sqrt j$, the mass at $j\ge k$ up to $L$ is bounded by the mass at $k$ times $\exp[-c'(\sqrt{j+1}-\sqrt{k+1})]$. Summing this bound by comparison with its integral gives $\mathbb P(T_n\ge k)=O((1+\sqrt k)q_{n,\zeta_n}(k))$, with the mass at $k$ as a lower bound. Consequently $(n-1)\mathbb P(T_n\ge k)=n^{1-a+o(1)}$, which tends to infinity for $a<1$ and to zero for $a>1$. The uniform distribution comparison gives the claim.

## Relation to earlier results

The conditional independent-allocation representation and the geometric-mean tilt originate in [Jeon, March and Pittel (2000)](https://doi.org/10.1214/aop/1019160330), Section 3. Their Lemmas 3.9 and 3.10 prove concentration under condition 4, and Question 1 asks for a Gaussian deficit. The main assertion here is removal of that condition in the regular-rate class of their Question 2, including logarithmic decay, with an explicit asymptotic scale and total variation approximation.

The factorial case already has substantial prior results. For branching weights $((k-1)!)^\alpha$, $0<\alpha<1$, Janson, Jonsson and Stefánsson [Janson, Jonsson and Stefánsson (2011), Theorems 2.5–2.6 and Remark 2.7](https://arxiv.org/abs/1104.2810) prove condensation, independent Gaussian or Poisson limits for counts of the small degrees, and approximation of the vector of counts by independent Poisson variables in total variation. The cyclic lemma identifies their degree-count law for $N$ edges with the allocation of $N-1$ particles to $N$ boxes with weights $w(k)=(k!)^\alpha$. For $N=n+1$, condition on a designated box being empty to obtain the present $n$-site allocation law. This event has probability tending to one by exchangeability, since the nonempty box count is $O_p(N^{1-\alpha})=o_p(N)$ by their theorem. In particular at $\alpha=1/4$, their equation (2.16) gives the correction $-(1-\alpha)N^{1-2\alpha}$ to the degree-two count with error $o_p(N^{1-2\alpha})$; equations (2.9)–(2.10) give the contribution $2\cdot 2^\alpha N^{1-2\alpha}(1+o_p(1))$ from degree-three vertices. Higher bounded degrees contribute lower orders. The resulting shift of $(2\cdot2^\alpha+\alpha-1)n^{1-2\alpha}(1+o_p(1))$ is larger than the Gaussian scale. Thus the counterexample to the literal center in Question 1 is already implicit in [Janson, Jonsson and Stefánsson (2011)](https://arxiv.org/abs/1104.2810). The factorial rates satisfy condition 4 and are distinct from the slow-rate regime of Question 2.

Janson [Janson (2012), Section 18.6, Problems 18.39–18.42 of the preprint](https://arxiv.org/abs/1112.0510) considers broader irregular weight sequences, including the general condition $w(k+1)/w(k)\to\infty$. His broader questions are not addressed here. Evans and Hanney [Evans and Hanney (2005), Section 4.4](https://doi.org/10.1088/0305-4470/38/19/R01) discuss the condensation mechanism for zero-radius generating functions. Jeon [Jeon (2010)](https://doi.org/10.1088/1751-8113/43/23/235002); [Jeon (2011)](https://doi.org/10.1088/1751-8113/44/25/255002) studies perfect condensation and sensitivity under perturbations of the rates; the latter non-complete-condensation example is a density-dependent dyadic-periodic perturbation, as described explicitly in [Jeon (2013), equation (1.5)](https://doi.org/10.12941/JKSIAM.2013.17.267). Those models are distinct from the present fixed regular rates with $ng(n)\to\infty$. The comparison with the 2010 and 2011 works is based on their abstracts and the explicit later description in [Jeon (2013)](https://doi.org/10.12941/JKSIAM.2013.17.267); their full texts were not available for comparison.

## AI Usage

OpenAI Dot developed the proof.

## AI Reviewers

An independent OpenAI Dot research agent checked the source question, the localization and tilt estimates, the total variation and moment arguments, and the relation to earlier condensation results. An additional independent check verified the corollary on the second-largest occupation.
