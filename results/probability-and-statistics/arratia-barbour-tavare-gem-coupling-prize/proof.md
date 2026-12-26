# A Better Coupling of Age-Ordered Cycles and GEM (2006)

Alexey Kravatskiy

## Abstract

Arratia, Barbour and Tavaré conjectured that their coupling of
age-ordered permutation cycles with GEM has the smallest possible
logarithmic cost. We disprove this by exchanging two equal-probability
events within each pair of steps. A harmonic-number identity counts the
opportunities for improvement. The same identity gives a direct proof of
the authors' Theorem 5.1 on the cost of their coupling.

## 1. Original question

List the cycle lengths $A_i^{(n)}$ of a uniform permutation of $n$ objects
by repeatedly taking the cycle containing the least unused label.
Pad the list with zeros. Let $(A_i)$ have the GEM$(1)$ law obtained by
successively breaking off independent uniform fractions of a unit stick.
For a coupling of these lists, write

$$
d_{\mathrm{GEM}}(n)=\mathbb E\sum_{i\ge1}|A_i^{(n)}-nA_i|.
$$

For independent uniform variables $V_0,V_1,\ldots,W_1,W_2,\ldots$, set

$$
Q=-V_0+\sum_{j\ge1}V_j\prod_{i=1}^{j}W_i,\qquad
 q=\mathbb E|Q|.
$$

Arratia, Barbour and Tavaré (ABT) proved that their common-uniform
coupling has limiting cost $q$ per unit of $\log n$
([Theorem 5.1 and (5.12)](https://user.math.uzh.ch/barbour/pub/Barbour/ABT_ThreeCouplings.pdf)). They asked whether it is optimal.

> “Any coupling of the age-ordered cycle lengths with the GEM has $\liminf_{n\to\infty}(\log n)^{-1}d_{\mathrm{GEM}}(n) \ge\mathbb E|Q|$, where $Q$ is specified by (5.12).”
>
> [ABT, author preprint, p. 4, §1.1, \$100 conjecture](https://user.math.uzh.ch/barbour/pub/Barbour/ABT_ThreeCouplings.pdf#page=4)

**Theorem 1.** There is a family of couplings, using the same GEM sample for all $n$, with

$$
\limsup_{n\to\infty}\frac{d_{\mathrm{GEM}}(n)}{\log n}
 \le q-\frac{10^{-19}}{32}.
$$

The exchange and the estimate of its gain occupy Sections 2–4.
Section 5 proves the natural-cost limit directly, so the argument is
self-contained.

## 2. An exact two-step exchange

In ABT's coupling [(5.2)–(5.4)](https://user.math.uzh.ch/barbour/pub/Barbour/ABT_ThreeCouplings.pdf), use independent uniforms
$U_i$ on $[0,1)$ to define two remaining lengths

$$
M_0=C_0=n,\qquad
 M_i=\lfloor M_{i-1}U_i\rfloor,\qquad C_i=C_{i-1}U_i.
$$

The decrements of $C$ are the scaled GEM pieces. The decrements of $M$
have the cycle law. Indeed, the first cycle of a permutation of $m>0$
objects has length $a$ in
$\binom{m-1}{a-1}(a-1)!(m-a)!=(m-1)!$ permutations for each $1\le a\le m$.
After relabeling, the remaining permutation is uniform. Both residuals
decrease to zero almost surely, since $M$ decreases strictly while positive
and $\mathbb E C_i=n2^{-i}$.

Group successive steps in pairs. A block starts with $M=m$ and
$C=m+e$, where $e\ge0$. For fresh uniforms $U,V$, put

$$
k=\lfloor mU\rfloor,\quad l=\lfloor kV\rfloor,\quad
 q_1=mU-k,\quad q_2=kV-l.
$$

Given the past, each cell $0\le l<k<m$ has mass $1/(mk)$.
Within it $(q_1,q_2)$ is uniform on the unit square by the change of
variables $U=(k+q_1)/m$, $V=(l+q_2)/k$.

Call a start good if $m\ge10^4$ and $0.99\le e\le1.01$.
At such a start take every even $k\in[0.49m,0.50m]$ and every integer
$l\in[0.49k,0.50k]$. Exchange the two labels in the following table.
Each row uses the fractional parts of its own natural cell.

$$
\begin{array}{c|c|c|c|c}
 &\text{cell}&q_1&q_2&\text{output}\\ \hline
 A&(k,l)&[0.98,0.99)&[0,0.01k/(k+1))&(k+1,l)\\
 B&(k+1,l)&[0,0.01)&[0.98,0.99)&(k,l)
\end{array}
$$

Leave all other labels and all continuous uniforms unchanged. The two
rectangles each have conditional mass $10^{-4}/(m(k+1))$. They are
disjoint across exchanges by parity and the cell labels, and
$l<k<k+1<m$. Thus every bounded test of the two integer residuals has
unchanged conditional expectation. Their conditional law depends only on
$m$. Induction over blocks proves equality of the entire discrete laws,
including the intermediate states. On each path the even endpoints agree.

## 3. A gain on both rectangles

The natural errors after the first and second steps are
$d_1=eU+q_1$ and $d_2=d_1V+q_2$. With endpoints fixed, the block cost
as a function of its middle error $d$ is

$$
L(d)=|e-d|+|d-d_2|.
$$

The exchange changes $d_1$ to $d_1-1$ on $A$ and to $d_1+1$ on $B$.
In both cells $0.48\le U,V\le0.52$, by the bounds on $k,l$ and
$m\ge10^4$. Substitution gives

$$
\begin{array}{c|cc}
     & d_1 & d_2\\ \hline
 A &[1.4552,1.5152]&[0.698496,0.797904]\\
 B &[0.4752,0.5352]&[1.208096,1.268304]
 \end{array}
$$

On $A$ we have $d_1>e>d_2>d_1-1$, and on $B$ we have
$d_1<e<d_2<d_1+1$. Hence the respective savings satisfy

$$
\begin{aligned}
 L(d_1)-L(d_1-1)&=4d_1-2e-2d_2-2>0.20,\\
 L(d_1)-L(d_1+1)&=2e+2d_2-4d_1-2>0.25.
 \end{aligned}
$$

There are at least $0.004m$ eligible even $k$ and at least $0.008k$
eligible $l$ for each, since $k\ge4900$. The $A$ rectangles alone have
conditional probability at least

$$
\sum_{k\ \mathrm{eligible}}\frac{10^{-4}(0.008k)}{m(k+1)}
 \ge 1.6\cdot10^{-9}.
$$

Thus every path saves a nonnegative amount and each good start gives
conditional expected saving at least $\gamma=10^{-10}$.

## 4. Counting good starts

Write $H_m=\sum_{i=1}^m1/i$, with $H_0=0$. A single step from $m>0$
lowers the expected harmonic number by exactly one, since

$$
\mathbb E H_k=\frac1m\sum_{k=0}^{m-1} H_k
 =\frac1m\sum_{i=1}^m\frac{m-i}{i}=H_m-1.
$$

The new error has mean at most $(e+1)/2$, since $q_1$ is uniform when
$m>0$ and zero otherwise. For a block, including at $m=0$, this gives

$$
\mathbb E H_l\ge H_m-2,\qquad \mathbb E d_2\le e/4+3/4.
$$

**Reaching a good start.** Suppose $m\ge R=10^8$ and $0\le e\le4$. Select an even
$k\in[m/1000,m/500]$, an integer $l\in[k/4,k/2]$, and

$$
q_1\in[0,0.008),\qquad q_2\in[0.99,0.999).
$$

There are at least $0.0004m$ such $k$ and $k/4$ such $l$ for each.
The probability is at least
$0.0004(0.008)(0.009)/4>10^{-9}=:\eta$.
Here $k\ge10^5$, $l\ge10^4$, $U\le0.00225$ and $V\le0.51$.
So $d_1\le0.017$ and $0.99\le d_2\le0.999+0.51(0.017)<1.01$.
The next start is good.

**Counting all opportunities.** Let $g(m,e)$ indicate a good start and let $N(m,e)$ be the expected
number of good starts from this state, including the present one.
Only finitely many can occur because the integer residual decreases.
We claim

$$
N(m,e)\ge g(m,e)+\frac{\eta}{4}(H_m-H_R-2e).
$$

For $m\le R$ the correction is nonpositive. Otherwise use induction on
$m$ in $N(m,e)=g(m,e)+\mathbb E N(l,d_2)$. The expected change in
$H_m-2e$ over a block is at least $3e/2-7/2$. For $e>4$ this is positive.
For $e\le4$ the term $\mathbb E g(l,d_2)\ge\eta$ covers the possible
loss of at most $7\eta/8$. This proves the claim.

Since $H_n\ge\log n$, we have $N(n,0)\ge(\eta/32)\log n$ for all
sufficiently large $n$. The sum of either list of decrements is at most
$n$ on every path, so each total cost is bounded by $2n$. Summing the
conditional gains, with no independence assumption on the savings, gives

$$
d_{\mathrm{new}}(n)\le d_{\mathrm{natural}}(n)
       -\frac{\gamma\eta}{32}\log n .
$$

## 5. A direct proof of ABT Theorem 5.1

We prove $d_{\mathrm{natural}}(n)/\log n\to q$.
Let $D(m,x)$ be the natural expected cost from residuals $m$ and
$m+x$, for $x\ge0$. The total masses give
$x\le D(m,x)\le 2m+x$, including $D(0,x)=x$.
If $(k,x')$ is the state after one step, then

$$
D(m,x)=\mathbb E\big[|x-x'|+D(k,x')\big].
$$

The term $qH_m$ pays $q$ per step in expectation while $m>0$.
We construct a correction depending on $x$ to account for the difference
between that constant and the actual cost.

**The stationary error.** Let $Y=V_1+W_2V_2+W_2W_3V_3+\cdots$. Its terms have means
$2^{-1},2^{-2},\ldots$, so the sum is finite almost surely with mean
one. For fresh independent uniforms $W,V$, put $Z_x=Wx+V$.
Then $Z_Y$ has the law of $Y$. By uniformity of $1-W$,

$$
\mathbb E|Y-Z_Y|=\mathbb E|(1-W)Y-V|=\mathbb E|W_1Y-V_0|=q.
$$

**A finite correction.** For an integer $t\ge0$, define

$$
B_0(x)=x,\qquad
 B_{t+1}(x)=\mathbb E\big[|x-Z_x|+B_t(Z_x)\big].
$$

The terminal charge $B_0(x)=x$ gives $x\le B_t(x)\le x+2t$
by induction, since $x\le|x-Z_x|+Z_x\le x+2$.
Each $B_t$ is 1-Lipschitz. Indeed, using the same $W,V$ at $x,y$
bounds the changes of the two terms by $(1-W)|x-y|$ and $W|x-y|$.

Set $b_t=B_{t+1}-B_t$. The first difference $b_0$ is 2-Lipschitz.
Each subsequent difference satisfies
$b_{t+1}(x)=\mathbb E b_t(Z_x)$, so its Lipschitz constant is at most
half the previous one. Stationarity gives $\mathbb E b_t(Y)=q$.
Consequently, with $r_t=2(1/2)^t$,

$$
|b_t(x)-q|\le r_t\mathbb E|x-Y|\le r_t(x+1).
$$

**Rounding within a cell.** For $m>0$ use the same $W,V$ to set $k=\lfloor mW\rfloor$ and
$U=(k+V)/m$. Then $U$ is uniform, $\lfloor mU\rfloor=k$ and the
natural next error is $x'=Ux+V$. This is the cell construction of
ABT [(5.14)–(5.15)](https://user.math.uzh.ch/barbour/pub/Barbour/ABT_ThreeCouplings.pdf). Since $|U-W|\le1/m$,
replacing $Z_x$ by $x'$ changes $|x-Z_x|+B_t(Z_x)$ by at most $2x/m$.
For $F(m,x)=B_t(x)+qH_m$, the harmonic identity therefore gives

$$
\left|\mathbb E\big[|x-x'|+F(k,x')\big]-F(m,x)\right|
 \le 2x/m+r_t(x+1).
$$

**Summing the errors.** Fix $t$ and an integer $M>2/r_t$. We claim that

$$
|D(m,x)-F(m,x)|\le C+4r_t(H_m+x),\qquad C=2M+2t+qH_M.
$$

For $m\le M$ this follows from the mass bounds on $D$ and the bounds
on $B_t$. For $m>M$, the one-step error above is at most $2r_t(x+1)$.
On the other hand,

$$
\mathbb E(H_k+x')\le H_m-1+(x+1)/2
                  =H_m+x-(x+1)/2 .
$$

Thus the expected decrease of $4r_t(H_m+x)$ covers the entire one-step
error. Apply the recursion for $D$, the triangle inequality and the
induction hypothesis at $k<m$ to prove the claim.

Set $m=n$ and $x=0$. Since $\log n\le H_n\le1+\log n$, division by
$\log n$ gives

$$
\limsup_{n\to\infty}
 \left|\frac{D(n,0)}{\log n}-q\right|\le 4r_t .
$$

Letting $t$ tend to infinity proves ABT Theorem 5.1. Combining this
[limit](https://github.com/alexlegeartis/MathNotSlop/blob/786b0efc6f49338c81d5e2e3e7afb67d414400f7/results/probability-and-statistics/arratia-barbour-tavare-gem-coupling-prize/lean/ABT/Limit.lean#L25-L43) with Section 4 and $\gamma\eta=10^{-19}$ proves [Theorem 1](https://github.com/alexlegeartis/MathNotSlop/blob/786b0efc6f49338c81d5e2e3e7afb67d414400f7/results/probability-and-statistics/arratia-barbour-tavare-gem-coupling-prize/lean/ABT.lean#L31-L43).
In particular, the new limsup is strictly below the proposed lower
bound on the liminf.

## 6. Related Work

[ABT (2006)](https://user.math.uzh.ch/barbour/pub/Barbour/ABT_ThreeCouplings.pdf) introduced the common-uniform coupling and proved
its cost asymptotic. Their proof of Theorem 5.1 compares errors up
to a time near $\log n$ and estimates the remaining terms.
Section 5 uses their within-cell construction but sums the errors
by induction on the integer residual. The exchange addresses the
age-ordered conjecture alone. The optimal coefficient remains unknown.

[Gnedin (2026)](https://doi.org/10.1007/s11083-026-09743-2) treats the order type of infinite size-biased
orders. [Haddad and Koukoulopoulos (2025)](https://doi.org/10.5802/jep.317) settle the optimal
order for the coupling of sorted prime factors of a random integer.
Those questions are distinct from the present one.

## AI Usage

OpenAI Dot developed the exchange and the original proof of the gain,
and checked the primary source and related literature. OpenAI Codex
(Astra 6.3 Max) formalized the result and developed the harmonic-number
argument and the direct proof of the natural-cost limit.

## AI Reviewers

An independent OpenAI research agent checked the original exchange,
conditional laws, cost bounds and summation of the gain.
