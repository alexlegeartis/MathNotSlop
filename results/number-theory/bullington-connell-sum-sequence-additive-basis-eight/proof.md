# Bullington (2007), the Connell sum sequence is an additive basis

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

**Original source.** Grady D. Bullington, “The Connell Sum Sequence”, Journal of Integer Sequences 10 (2007), Article 07.2.6, §5 p.9, https://cs.uwaterloo.ca/journals/JIS/VOL10/Bullington/bullington7.pdf#page=9. Published Jan23 2007. Source pp1–2 and Definition1.3 identify sequence C(n)=1,2,4,5,7,9,..., and partial sums A(n)=1,3,7,12,19,28,... (A122793). §5 asks whether there is a uniform finite bound on the number of these partial sums needed to express every positive integer, explicitly allowing repeated summands. The source notes 37 cannot be expressed with three. This is the full original existence question, not the unasked exact least order.

**Theorem.** Every positive integer is a sum of at most eight members of the Connell sum sequence (OEIS A122793). The exact least order is not asserted.

## Quadratic blocks

Put $A(0)=0$, $A(i)=\sum_{j=1}^i C(j)$, and $T_r=r(r+1)/2$. The r-th row of Connell's triangle comprises indices $T_{r-1}+1,\ldots,T_r$. By the row rules, $C(i)=2i-r$ on this row. Indeed it is true at i=1, increments are 2 within a row, and its formula increments by 1 across a row boundary. Since $1\le r\le i$, for each i≥1 we have


$$
i\le C(i)\le 2i,\qquad i(i+1)/2\le A(i)\le i(i+1).
$$


In each row, A has consecutive second differences 2, so agrees at all its indices with a quadratic polynomial in i of leading coefficient 1 (the constant summing previous rows is immaterial).

Choose $c_r=T_{r-1}+\lfloor(r+1)/2\rfloor$ and $h_r=\lfloor(r-1)/2\rfloor$. For any integer $0\le t\le h_r$, both indices $c_r\pm t$ stay in the same row, and hence


$$
A(c_r-t)+A(c_r+t)=2A(c_r)+2t^2.
$$


Write $B_r=6A(c_r)$. Legendre's three-square theorem implies that, for every integer $0\le m\le h_r^2$ not of the form $4^a(8b+7)$, with nonnegative integers a,b, the number $B_r+2m$ is a sum of six members of the sequence: write $m=t_1^2+t_2^2+t_3^2$ with nonnegative integers $t_j\le\sqrt m\le h_r$, then add the three symmetric pairs. Repetition and t=0 are allowed.

## Filling the intervening gaps

Fix $N\ge B_{4096}$ and choose the unique $r\ge4096$ for which $B_r\le N<B_{r+1}$ (the base sequence strictly increases unboundedly). Put $R=N-B_r$. We have $c_{r+1}-c_r\le r+1$ and $c_{r+1}\le (r+1)(r+2)/2$, so


$$
0\le R< B_{r+1}-B_r
\le16(r+1)c_{r+1}\le 16(r+1)^3.
$$


Choose the unique integer $k\ge0$ with $A(k)\le R<A(k+1)$, and let $D=R-A(k)$. Using the previous estimates,


$$
k\le\sqrt{2R}<6(r+1)^{3/2},\qquad 0\le D<C(k+1)\le 2(k+1)<12(r+1)^{3/2}+2.
$$


For $r\ge4096$, $(r+1)^{3/2}<2r^{3/2}$ and $\sqrt r\ge64$ give $D<3r^2/8+2$. Also $h_r\ge(r-2)/2$, so $2h_r^2+1\ge(r-2)^2/2+1>3r^2/8+2$ (the difference is $r^2/8-2r+1>0$). We now adjust the remainder by one possible sequence member to guarantee the three-square theorem applies. Choose an integer $\epsilon\in\{0,1,3,7,12\}$ as follows; these are A(0),...,A(4).
* If D is even, let $m_0=D/2$. Choose $\epsilon=0$ when $D<12$ or $m_0\equiv1,2\pmod4$; otherwise choose $\epsilon=12$.
* If D is odd, let $m_0=(D-1)/2$. Choose $\epsilon=1$ when $D<7$ or $m_0\equiv1,2\pmod4$; otherwise choose $\epsilon=3$ for $m_0\equiv3\pmod4$, and $\epsilon=7$ for $m_0\equiv0\pmod4$.

In every case $m=(D-\epsilon)/2$ is an integer with $0\le m\le\lfloor D/2\rfloor\le h_r^2$. For even D with epsilon=12 we subtract 6 from m_0≥6 and obtain residue 2 or 1 modulo 4. For odd D with epsilon=3 we subtract 1 from m_0≥3 and obtain residue 2; with epsilon=7 we subtract 3 from m_0≥4 and obtain residue 1. In cases with unchanged small m_0 (0 through 5) it is a sum of at most three squares directly. All other cases have residue 1 or 2 modulo 4, which cannot have the forbidden form $4^a(8b+7)$. This proves the claimed three-square representation in every case.

We obtain


$$
N=(B_r+2m)+A(k)+\epsilon.
$$


The first term needs six sequence members, A(k) one if k>0, and the final term at most one since each positive epsilon is a member. Thus at most eight positive sequence members suffice.

## The remaining finite initial interval without a large enumeration

In fact every integer $1\le N\le10^{15}$ needs at most eight summands. First, all integers from 0 to 36 are sums of at most three terms from $\{1,3,7,12,19,28\}$ (0 uses no terms). For clarity, those requiring exactly three can be listed with witnesses:


$$
\begin{array}{c|lc|lc|l}
5&1+1+3&9&1+1+7&11&1+3+7\\
16&1+3+12&17&3+7+7&18&3+3+12\\
21&1+1+19&23&1+3+19&25&1+12+12\\
27&1+7+19&30&1+1+28&32&1+3+28\\
33&7+7+19&34&3+3+28&36&1+7+28
\end{array}
$$


Every other positive integer up to 36 is a member of the set or the sum of two of its members, directly by the six displayed values.

The following elementary propagation avoids checking the much larger finite range. If every integer in $[0,H]$ needs at most ell summands and $q=\lfloor(H+1)/2\rfloor$, then every integer in $[0,q(q+1)/2-1]$ needs at most ell+1 summands. To see it, $N\le q(q+1)/2-1<A(q)$; greedily choose A(k)≤N<A(k+1) with k≤q−1. The remainder is at most $C(k+1)-1\le2q-1\le H$, so uses ell summands. No term A(0)=0 must actually be included.

Starting from H=36, successive values bounded by the propagation are


$$
36,\ 170,\ 3654,\ 1600000,\ 320000000000,\ 10^{15}.
$$


Indeed the respective q are 18,85,1827,800000,160000000000, and each next displayed bound is at most q(q+1)/2−1. Each step costs one additional term; five steps give eight. Finally $c_{4096}\le T_{4096}=8390656<9\cdot10^6-1$, so
$B_{4096}\le8c_{4096}(c_{4096}+1)<8(9\cdot10^6)^2<10^{15}$.
The two ranges overlap and cover all positive integers. This proves the theorem.

## Prior and scope

Original source already supplies the row rules, partial-sum formula, and 37 obstruction to three summands, which are credited. The arithmetic ingredient is Legendre's three-square theorem; no novelty in that theorem or the Connell sum formula. The initial ten-term proof used four squares; an independent reviewing agent supplied the residue-adjusted three-square improvement establishing eight terms. The new ingredient is the symmetric-pair filling near bases of size order r^4, whose spacing is order r^3 and whose greedy remainder is order r^{3/2}, less than the available order r^2 quadratic correction. OEIS A122793 https://oeis.org/A122793/internal known formulas include Chai Wah Wu July26 2022 exact formula, but no additive-basis solution. No earlier exact additive-basis solution was located; the original row formulas and classical theorem are credited.

## AI Usage
OpenAI Dot developed the quadratic-block and greedy-gap argument; an independent reviewing agent supplied the residue improvement.

## AI Reviewers
Two separate OpenAI Dot agents checked the original and strengthened versions, respectively.
