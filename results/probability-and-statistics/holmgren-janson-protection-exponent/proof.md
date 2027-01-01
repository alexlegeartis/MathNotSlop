# Sharp exponential protection rates in random search trees (2016)

Alexey Kravatskiy. Research led by OpenAI Dot. First published 25 December 2026; revised 1 January 2027.

We give an alternative proof of Zixuan He’s exact logarithmic decay rate (14 December 2026) for the limiting fraction of protected internal nodes in random m-ary search trees, a question raised by Holmgren and Janson in 2016. The rate is the inverse saturation speed. The proof uses marked renewal intervals to detect shallow internal leaves, then iterates the initially empty-root probability recurrence. It gives an explicit finite-depth lower bound and a unique variational minimizer.

## Original question and result

A node is $k$-protected if every leaf in its fringe subtree (including the node itself if it is a leaf) is at distance at least $k$. Empty children are not nodes of the internal tree. Let $P_k(m)$ be the almost-sure limit of the fraction of $k$-protected nodes in a random $m$-ary search tree as the number of keys tends to infinity. In [Holmgren and Janson, arXiv:1601.03691v1, §10.1, p. 60, following Theorem 10.7](https://arxiv.org/pdf/1601.03691v1#page=60), and in the published survey [*Probability Surveys* 14 (2017), p. 116](https://doi.org/10.1214/16-PS272), the authors ask whether the established binary exponential decay extends to all $m\ge3$:

> We conjecture that this holds for $m\ge3$ too, but leave that as an open problem.

This historical question was answered by Zixuan He, [*The exact logarithmic decay rate of protection in m-ary search trees*, 14 December 2026, Theorems 1–2](https://worldresearchstate.com/research/papers/WRS-P009652/v/1/), before the original version of this note. He also noted that the coarse exponential bounds already follow from Holmgren–Janson's height and saturation estimates. We give an alternate derivation of the exact logarithmic rate, using a marked renewal process to find shallow leaves and a direct scalar estimate to amplify their effect. The argument includes the explicit finite lower constant and uniqueness of the variational minimizer.

**Theorem.** For every integer $m\ge2$, put
$$
  \phi_m(\theta)=\prod_{i=1}^{m-1}\frac{i}{i-\theta},\qquad
  v_m=\min_{0<\theta<1}\frac{\log m+\log\phi_m(\theta)}{\theta}.
$$
The minimum is attained at a unique $\theta_m\in(0,1)$. For every integer $k\ge1$,
$$
 P_k(m)\ge \frac{\theta_m}{1+\theta_m}e^{-v_m k},
 \qquad
 \lim_{k\to\infty}\frac{-\log P_k(m)}k=v_m.
$$
Thus $P_k(m)$ has exact logarithmic rate $v_m$; a multiplicative asymptotic equivalent is not claimed.

**Proof.** *The variational minimum.* Write $F(\theta)=\log m+\log\phi_m(\theta)$. Each factor of $\phi_m(\theta)$ is at least one, so $F(\theta)/\theta\ge\log m/\theta\to\infty$ as $\theta\downarrow0$. Since the factor with $i=1$ is $(1-\theta)^{-1}$, $F(\theta)/\theta\ge-\log(1-\theta)\to\infty$ as $\theta\uparrow1$. As the ratio is positive and continuous inside the interval, it attains its minimum on a closed subinterval of $(0,1)$. To see uniqueness without differentiating, for distinct $x,y\in(0,1)$ put $z=(x+y)/2$. The identity
$$
 (i-z)^2-(i-x)(i-y)=(x-y)^2/4>0
$$
gives $\phi_m(z)^2<\phi_m(x)\phi_m(y)$ by multiplication over the nonempty set of factors. Hence $2F(z)<F(x)+F(y)$. If $x,y$ both minimized $F(\theta)/\theta$ at value $v$, this strict inequality would give $F(z)<vz$, a contradiction.

*The internal search tree and its birth front.*

Start with one internal key at the root at time zero. We use Holmgren–Janson's Crump–Mode–Jagers description, [§7.2, p. 43, equation (7.14)](https://arxiv.org/pdf/1601.03691v1#page=43). At each vertex $u$, put
$$
 L_{u,i}=S_u+E_{u,i},\quad
 S_u=\sum_{j=2}^{m-1}Y_{u,j},\quad
 Y_{u,j}\sim\operatorname{Exp}(j),\quad E_{u,i}\sim\operatorname{Exp}(1).
$$
Here $i=1,\ldots,m$, all the variables within a life history before forming these delays are independent, and life histories at different vertices are independent copies. An empty sum is zero for $m=2$. The delays of siblings share $S_u$, so they are not independent in general. The model is nonexplosive: as explained in §7.2, its number of gaps is a Yule process started at two, so each finite time has finitely many internal nodes.

Index the complete potential tree by finite words $u$ over $m$ labels, and define the internal birth times $B_{\varnothing}=0$, $B_{ui}=B_u+L_{u,i}$. At time $t\ge0$, a word $u$ is an internal leaf precisely when $B_u\le t<B_{ui}$ for all $i$. Let $q_k(t)$ be the probability that no such leaf occurs at depth less than $k$. Let $h_k(t)$ be the probability that the root is internal and internally $k$-protected when it starts empty.

The first key of an empty root arrives independently at rate one. Consequently
$$
 h_k(t)=\int_0^t e^{-s}q_k(t-s)\,ds.
$$
The internal-root stopped fringe-tree law in §7.2 and Theorem 5.14, and (10.11) in §10.1, give the two exact representations
$$
 P_k(m)=\int_0^\infty e^{-t}q_k(t)\,dt
       =2\int_0^\infty e^{-t}h_k(t)\,dt.                    \tag{1}
$$
They also agree by Tonelli applied to the preceding convolution. In particular these are the limiting fractions of internal nodes, not a fraction among empty and internal roots together.

If $f$ denotes the density of $\sum_{i=1}^{m-1}\operatorname{Exp}(i)$, with independent summands, the source's (10.6)–(10.8) give $h_0(t)=1-e^{-t}$ and
$$
 h_{j+1}(t)=\int_0^t f(s)
  \left[(h_j(t-s)+e^{-(t-s)})^m-e^{-m(t-s)}\right]\,ds.     \tag{2}
$$
After the initial root acquires $m-1$ keys, all its children start independently as empty roots. Each child must be empty or internally $j$-protected, and at least one must not be empty. This explains the subtraction in (2). In particular $0\le h_j(t)$ and $h_j(t)+e^{-t}\le1$. Also $0\le f\le1$ and $\int_0^\infty f=1$: convolving the rate-one exponential density, bounded by one, with the probability law of the other positive summands preserves both properties. The densities and the probabilities $h_j$ can be extended by zero at negative times for measurability on the real line. All convolution domains are bounded nonnegative intervals, so the convention for $q_j$ at negative times is immaterial.

Let $M_r=\max_{|u|=r}B_u$ be the last internal birth at depth $r$. Each fixed path of length $r$ uses independent life histories; its delay is a sum of $r$ copies of the sum of exponentials of rates $1,\ldots,m-1$, with moment-generating function $\phi_m(\theta)^r$. Thus every nontrivial path birth time has a continuous distribution and finite mean. The finite maximum $M_r$ is also atomless when $r>0$, and integrable since it is at most the sum of all birth times at that depth.

By the exponential Markov inequality and a union bound over the $m^r$ paths, at the minimizer $\theta=\theta_m$ we have
$$
 {\mathbb P}(M_r>v_mr+x)
 \le m^r\phi_m(\theta)^r e^{-\theta(v_mr+x)}
 =e^{-\theta x}.                                             \tag{3}
$$
For $t\ge M_k$, every vertex at depth less than $k$ has all its children already internal. This gives
$q_k(t)\ge{\mathbb P}(M_k\le t)$; integrating (3) against the independent exponential stopping time in (1), we obtain
$$
 P_k(m)\ge\int_{v_mk}^{\infty}e^{-t}
 \big(1-e^{-\theta_m(t-v_mk)}\big)\,dt
 =\frac{\theta_m}{1+\theta_m}e^{-v_mk}.                        \tag{4}
$$

We use one earlier growth theorem rather than reproving it. Holmgren–Janson's [§13.3, proof of Theorem 13.25, equation (13.85), Lemma 13.28 (13.87), Example 13.35, p. 86](https://arxiv.org/pdf/1601.03691v1#page=82) concerns the saturation level $S(T_t)$, the last generation whose every possible vertex is already born. Their internal model satisfies (A1)–(A5) and (A6$\psi$), as verified in §7.2. Its Malthusian parameter is $1$, and their transform $\widehat\mu(-\theta)=m\phi_m(\theta)$, finite for $0<\theta<1$. Their inverse saturation speed is precisely $v_m$. In continuous time,
$S(T_t)/t\to1/v_m$ almost surely. For any $0<c<v_m$, choose $1/v_m<a<1/c$. On $M_r<cr$, generation $r$ is full by time $cr$, so $S(T_{cr})/(cr)\ge1/c>a$. It follows that ${\mathbb P}(M_r\ge cr)\to1$. In particular, if $0<c<v_m$, there exists an integer $\ell>0$ such that
$$
 \mu:={\mathbb E}M_\ell>c\ell.                                \tag{5}
$$
Indeed use the preceding probability estimate with a number strictly between $c$ and $v_m$, and bound the expectation below by that number times $\ell$ times the probability. Our use of the saturation theorem is precisely this finite-mean block estimate, not a claim that absence of shallow leaves is equivalent to saturation.

*A uniform shallow-leaf obstruction.*

Fix $0<c<v_m$ and choose $\ell$ by (5). Starting with the root, repeatedly select the latest-born depth-$\ell$ descendant of the current vertex, breaking ties by a fixed order of the labels. If $U_j$ is the selected vertex of depth $j\ell$, put $T_j=B_{U_j}$, with $T_0=0$. To make the marked life intervals bounded, define a positive duration at any vertex by
$$
 D_u=\frac1{1+\sum_{i=1}^{m}1/L_{u,i}}.
$$
It is at most one and at most each child delay. The interval $[B_u,B_u+D_u)$ is therefore part of an actual internal leaf interval. Write $D_j=D_{U_j}$.

The pairs $(T_{j+1}-T_j,D_j)$ are independent with the common law of $(M_\ell,D_{\varnothing})$. Here is why the choice of latest endpoint does not introduce a size bias. At depth $j\ell$, both the currently chosen vertex $U_j$ and every preceding pair are determined by the life histories of vertices of depth strictly less than $j\ell$. For any fixed depth-$j\ell$ vertex $w$, its future subtree has the original law, independent of all those histories. More precisely, the finitely many life histories of depths below $j\ell$ and the countable family indexed by descendants of $w$ are disjoint subfamilies of independent life histories. Any measurable event invariant under changes of all other coordinates is measurable in the first family: fix the remaining coordinates at one arbitrary positive array and take the measurable section. Partition a preceding-history event according to the finitely many possible values $w$ of $U_j$. Independence on each piece gives the same future law and its probability factor. Summing over $w$ proves this independence for the selected subtree. Induction over the successive finite rectangles of pair events proves the asserted independent identical law. It is important that the most recent selection has not sampled the endpoint's own life history.

Each $D_j>0$ and $D_j\le T_{j+1}-T_j$. Hence the marked intervals are disjoint. We use the classical key renewal theorem, for example [Durrett, *Probability: Theory and Examples*, 5th ed., Theorem 2.6.12 and Lemma 2.6.13, pp. 101–103](https://sites.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=109). For any independent identically distributed cycle pairs $(W_j,D_j)$ with $0<D_j\le W_j$, nonarithmetic $W_j$ of finite positive mean $\mu$, and finite ${\mathbb E}D_j$, the probability that $t$ belongs to one of the marked initial intervals tends to ${\mathbb E}D_j/\mu$. Indeed, write the disjoint-union probability as
$$
 R(t)=\sum_{j\ge0}{\mathbb E}
   \big[{\bf1}_{\{T_j\le t\}}\,{\mathbb P}(D_0>t-T_j)\big].
$$
The mark of cycle $j$ is independent of the preceding time sum $T_j$, though it need not be independent of that cycle's length. This is the renewal convolution with forcing ${\mathbb P}(D_0>x)$, which is decreasing, bounded, and integrable with integral ${\mathbb E}D_0$, hence directly Riemann integrable. The key renewal theorem gives the limit. In our case $W=M_\ell$ has no atoms and is integrable; $0<D\le1$ implies finite positive mark mean. Consequently $R(t)\to\rho:={\mathbb E}D_{\varnothing}/\mu>0$. Choose $T\ge0$ so $R(t)>\rho/2$ for $t\ge T$.

Let $n=\lfloor k/\ell\rfloor$ and choose $c\ell<b<\mu$. For all sufficiently large $k$, $ck\le bn$ because $k<\ell(n+1)$. The strong law of large numbers for the independent cycle lengths (Durrett, Theorem 2.4.1, also Theorem 2.5.10) gives
$$
 {\mathbb P}(T_n\le ck)\le{\mathbb P}(T_n\le bn)\longrightarrow0.
$$
If a covering leaf interval at time $t\le ck$ comes from an index $j<n$, its vertex has depth $j\ell<k$. Otherwise $j\ge n$, so $T_n\le T_j\le t\le ck$. Thus the union of covering intervals at $t\le ck$ is contained in the union of the event that the root is not $k$-protected and the event $T_n\le ck$. For large $k$ and all $T\le t\le ck$, the union bound gives
$$
 1-q_k(t)\ge R(t)-{\mathbb P}(T_n\le ck)\ge\rho/4 .
$$
For $0\le t\le T$ there is a uniform obstruction already at the root. Conditional on the common fertility delay $S_{\varnothing}\ge0$, the probability that all $m$ children remain unborn is
$\exp[-m(t-S_{\varnothing})_+]\ge e^{-mt}\ge e^{-mT}$.
For $k\ge1$ this is an event preventing $k$-protection. Taking $\delta=\min(\rho/4,e^{-mT},1/2)>0$ gives
$$
 \sup_{0\le t\le ck} q_k(t)\le1-\delta                         \tag{6}
$$
for all sufficiently large $k$. The first-key convolution, whose total mass on $[0,t]$ is at most one, gives the same bound for $h_k(t)$. This is a uniform gap below the birth front, not a monotonicity assertion about the rank as a function of time.

*From a gap to superexponential decay by the recurrence.*

We can amplify (6) by the scalar recurrence alone, without a second branching argument. For $h,e\ge0$, $h+e\le1$, let
$G_m(h,e)=(h+e)^m-e^m$. The identity
$$
 G_{j+1}(h,e)=h(h+e)^j+eG_j(h,e)
$$
first gives $0\le G_j(h,e)\le jh$ by induction. Since $m\ge2$, it also gives
$$
 G_m(h,e)\le h(h+e)+e(m-1)h=h(h+me).                          \tag{7}
$$
The second bound tends to a linear bound with an arbitrarily small coefficient when both $h$ and $e$ are small.

First control bounded times. For any $\lambda>0$, induction in (2), using $G_m(h_j(u),e^{-u})\le mh_j(u)$ and $f(s)\le1$, yields
$$
 h_j(t)\le (m/\lambda)^j e^{\lambda t}\qquad(t\ge0).          \tag{8}
$$
Indeed $h_0\le1$; if the estimate holds at level $j$, the integral at level $j+1$ is at most
$$
 m(m/\lambda)^j e^{\lambda t}\int_0^t e^{-\lambda s}\,ds
 \le (m/\lambda)^{j+1}e^{\lambda t}.
$$
This substitutes an elementary exponential barrier for the factorial estimate and is enough for all fixed finite cutoffs.

We give explicitly the iteration used on growing time windows. Suppose $0<c<c'<v_m$ and $h_j(t)\le b<1$ for all sufficiently large $j$ and $0\le t\le c'j$, where $b\ge0$. Choose an integer $d\ge2$ so $c\le c'(1-1/d)$. For a large integer $k$, put $r=\lfloor k/d\rfloor$, $j_0=k-r$. Then $ck\le c'j_0$, so the bound $b$ applies throughout $[0,ck]$ at all levels $j_0,\ldots,k$.

Choose $a\in(b,1)$ and $T\ge0$ so $me^{-T}\le a-b$. Fix $p\in(0,1)$ and put $\lambda=m/p$, $C=m e^{\lambda T}$. By (8) and the crude linear bound, for $0\le u<T$ and $j_0\le j<k$ the bracket in (2) is at most $Cp^{j_0}$. If $u\ge T$, (7) bounds that bracket by $ah_j(u)$. Since the density $f$ has mass one, an induction from $h_{j_0}\le1$ gives, for $0\le t\le ck$ and $0\le i\le r$,
$$
 h_{j_0+i}(t)\le\max\{a^i,Cp^{j_0}\}.
$$
For the induction step the large-age bracket is at most $a\max(a^i,Cp^{j_0})$, the small-age bracket is at most $Cp^{j_0}$, and $a<1$. This proves the claimed maximum bound after integration. In particular,
$$
 \sup_{0\le t\le ck}h_k(t)\le\max\{a^r,Cp^{j_0}\}.           \tag{9}
$$
Both $r$ and $j_0$ tend to infinity. Taking $b=1-\delta$ from (6) at $c'$, (9) first proves uniform convergence of $h_k$ to zero below any smaller speed $c$.

For an arbitrarily prescribed exponent $B>0$, apply this uniform convergence at the intermediate speed $c'$. In (9) take $a=e^{-2Bd}$, $b=a/2$, $p=e^{-4B}$. For large $k$, the necessary bound $h_j\le b$ holds throughout the specified windows. As $k<d(r+1)\le2dr$ for $r\ge1$, we have $a^r\le e^{-Bk}$. Also $2j_0\ge k$, so $Cp^{j_0}\le Ce^{-2Bk}\le e^{-Bk}$ for sufficiently large $k$, with $C$ fixed. We obtain the desired uniform superexponential bound:
$$
 \forall\, 0<c<v_m,\ B>0,\quad
 \sup_{0\le t\le ck}h_k(t)\le e^{-Bk}
 \quad\text{for all sufficiently large }k.                 \tag{10}
$$
The two intermediate speeds for (6) and (9) may be chosen strictly between $c$ and $v_m$, so each shrinking window is legitimate.

Finally, using $B=c$ in (10), split (1) at $ck$ and use $h_k\le1$ afterwards:
$$
 P_k(m)\le 2e^{-ck}+2e^{-ck}=4e^{-ck}.
$$
For each $c<v_m$ this holds eventually. The lower bound (4) and this upper bound squeeze $-k^{-1}\log P_k(m)$ to $v_m$. $\square$

## Related work

Bóna and Pittel, [*Advances in Applied Probability* 49 (2017), 850–876](https://doi.org/10.1017/apr.2017.24), [arXiv:1412.2796v3](https://arxiv.org/abs/1412.2796v3), Theorems 3.1–3.2 and equation (34), proved binary exponential decay, with upper bound $(6k+7)3^{-k}/3$ and lower bound $\gamma e^{-k/\alpha_0}$ for $P_{k+1}(2)$, where $\gamma>0$ and $\alpha_0\approx0.373$ is the smaller positive root of $\alpha+\alpha\log(2/\alpha)-1=0$. Their [corrigendum (2022)](https://doi.org/10.1017/apr.2021.42) corrects other expressions, not these bounds. Thus $v_2=1/\alpha_0$ was already a binary lower-bound exponent. Holmgren, Janson and Šileikis, [*Electronic Journal of Combinatorics* 24 (2017), P2.51, Theorem 3.7](https://doi.org/10.37236/6374), proved a central limit theorem for counts of 2-protected nodes when $2\le m\le26$, in the tree-size limit rather than the depth tail.

[He's Theorem 1](https://worldresearchstate.com/research/papers/WRS-P009652/v/1/) gives exactly the above logarithmic rate. His Theorem 2 is stronger than (10): it bounds the internal-root probability $q_k$, not $h_k$. He tilts a fixed path law and uses a supercritical block process with bounded edge delays, choosing a fresh endpoint by breadth-first search. Our proof selects successive latest-born descendants and uses marked-renewal coverage, then amplifies the deficit through the empty-root recurrence and (7). The finite lower constant in (4) follows from the same union-bound method as his lower logarithmic bound. Later, [Blake Stone](https://github.com/blakestone-x/math/blob/88d8c2472cbd9c79125bf3eaa833b3213e6fb4f4/Probability/Holmgren-Janson-Mary-Search-Tree-Exponential-Protection-Tail-20261227/paper.md) gave general first- and last-birth estimates implying exponential order, not the exact rate. Here we claim a different proof of the known answer, not a multiplicative asymptotic equivalent or a finite-tree maximum-rank result.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/c4c10a100fc9864848b018fb5abf4014748ef13a/results/probability-and-statistics/holmgren-janson-protection-exponent/lean) verifies the theorem for the actual word-indexed internal-tree leaf event. Its explicit typed inputs are the established internal life-history and fixed-path distribution laws, the empty-root recurrence and stopped fringe law, and the one-sided saturation bound of Holmgren and Janson, together with the marked-interval consequence of the classical key renewal theorem and the strong law, applied as above. The stopped probability is identified with the limiting empirical fraction by the source theorem, rather than a Lean construction of the permutation model. The selected-endpoint independence, birth-time and block-mean estimates, probability bounds, scalar iteration and variational minimum are all checked. No input uses He or Stone's results. All fifteen modules, including HJ.protection_exponent, were independently replayed and the fourteen axiom reports contain only propext, Classical.choice and Quot.sound. See the [reproduction guide](lean/README.md) for the build order.

## AI Usage

OpenAI Dot developed the argument and formalization.

## AI Reviewers

Separate AI reviewers checked the source question, proof and typed inputs, and independently replayed the fifteen Lean modules and axiom reports.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/probability-and-statistics/holmgren-janson-protection-exponent/note.pdf) gave the same logarithmic-rate theorem by a regenerative argument. We now use the earlier saturation theorem, a bounded subinterval mark and scalar recurrence, record formal coverage and credit He's prior solution (including his stronger internal-clock conclusion). The mathematical theorem is unchanged; this is an alternative proof.

## References

See the [bibliography](refs.bib) and linked sources above.
