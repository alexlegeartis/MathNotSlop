# Width-k Descent Polynomials for 321-Avoiding Permutations (2017)

Robert Davis asked for a closed formula or simple recurrence for the width-$k$ descent generating polynomial on $321$-avoiding permutations in [Question 3.5, p. 8, arXiv:1701.04788v1 (2017)](https://arxiv.org/pdf/1701.04788v1#page=8) and [Question 15, p. 10, JIS 20 (2017), Article 17.6.3](https://cs.uwaterloo.ca/journals/JIS/VOL20/Davis/davis6.pdf#page=10).

For $k\geq1$, write $\operatorname{des}_k(\pi)=\#\{i:1\leq i\leq n-k,\ \pi(i)>\pi(i+k)\}$ and $F_{n,k}(q)=\sum_{\pi\in\operatorname{Av}_n(321)}q^{\operatorname{des}_k(\pi)}$. The statistic is zero for $n\leq k$.

## Recurrence

Use states $(h,A,B)$ with $h\geq0$ and $A,B$ binary words of length $k$, oldest bit first. Initialize $W_0(0,0^k,0^k)=1$ and all other entries to zero. At each step $j$ and for each $a,b\in\{0,1\}$, except when $h=0,b=1$, set
\[
 h'=h+a-b,\quad A'=(A_2,\dots,A_k,a),\quad B'=(B_2,\dots,B_k,b),\quad
 d=\sum_{\ell=1}^kA'_\ell.
\]
Let $e=0$ unless $A_1=1,a=0$. In that case $d\leq k-1$ and
\[
e=\mathbf 1\left\{h'+\sum_{\ell=k-d}^k B'_\ell>d\right\}.
\]
Add $q^eW_{j-1}(h,A,B)$ to $W_j(h',A',B')$, starting each new layer from zero. The result is
\[
 F_{n,k}(q)=\sum_{A,B\in\{0,1\}^k}W_n(0,A,B).
\]

### Proof

The strict excedance entries of a $321$-avoiding permutation form an increasing subsequence, since two decreasing strict excedances at positions $i<j$ would force a smaller value after $j$ (there are more than $j-1$ values below $\pi(j)$). The complementary entries also increase: a decrease at positions $i<j$ with $\pi(i)\leq i$ leaves a smaller value after $i$ and hence forces a larger value before $i$. Conversely a union of two increasing subsequences avoids $321$.

Let $E=\{e_1<\cdots<e_r\}$ be the positions of strict excedances and $V=\{v_1<\cdots<v_r\}$ their values. Then $e_s<v_s$ and $\pi(e_s)=v_s$, with complementary values filled increasingly at complementary positions. Conversely any such pair of equal-size subsets defines a permutation with precisely these strict excedances, since $|V\cap[t]|\leq|E\cap[t]|$ ensures that the $s$-th complementary value is no larger than the $s$-th complementary position. This is the classical excedance code underlying Billey–Jockusch–Stanley; see [Callan, §§4, 7](https://arxiv.org/pdf/0711.2684#page=4).

Read the membership bits $\alpha_t=1_{t\in E},\beta_t=1_{t\in V}$ of the two subsets, padding both by zeros for $t\leq0$. The height $H(t)=|E\cap[t]|-|V\cap[t]|$ has $H(0)=H(n)=0$. The inequalities $e_s<v_s$ are equivalent to $\beta_t=1$ only if $H(t-1)>0$. This gives exactly the allowed transitions. The memory words store the last $k$ membership bits at each step.

A width-$k$ descent at $i,j=i+k$ can happen only for $i\in E,j\notin E$. In the two increasing subsequences the order is increasing, and in the remaining membership case $\pi(i)\leq i<j<\pi(j)$. At a potential descent let $r_i=|E\cap[i]|,\ s_j=j-|E\cap[j]|,\ d=|E\cap(i,j]|$. Then $\pi(i)=v_{r_i}$ and $\pi(j)=w_{s_j}$, where $w_s$ are the complementary values in order. There are exactly $v_{r_i}-r_i$ complementary values strictly below $v_{r_i}$. Thus
\[
\begin{aligned}
 \pi(i)>\pi(j)
 &\iff v_{r_i}-r_i\geq s_j
 \iff v_{r_i}\geq j-d\\
 &\iff |V\cap[j-d-1]|<r_i
 \iff H(j)+|V\cap\{j-d,\dots,j\}|>d .
\end{aligned}
\]
Since $j\notin E$, $d+1\leq k$. This is precisely the recurrence's local test using the current height and the last $d+1$ value-membership bits. The oldest position bit of the preceding memory is $\alpha_{j-k}$ and the new bit is $\alpha_j$, so the test applies exactly when $i\in E,j\notin E$. The initial zero padding automatically forbids spurious descents in the first $k$ steps. Consequently every full walk has weight $q^{\operatorname{des}_k(\pi)}$ and terminal height zero enumerates precisely the desired code pairs.

Complementing the values of a permutation exchanges $321$- and $123$-avoidance and width-$k$ descents/ascents. The $123$-avoiding polynomial is $q^{\max(n-k,0)}F_{n,k}(q^{-1})$.

There are at most $(j+1)4^k$ states at layer $j$ and four outgoing transitions per state. Thus the recurrence takes $O(n^2 4^k)$ polynomial shifts/additions, or $O(n^3 4^k)$ integer coefficient additions with dense coefficient vectors; window tests can be prepared from the binary memories. These are polynomial in $n$ for fixed $k$, not polynomial in variable $k$.

For $k=2$ the first nontrivial examples are $F_{3,2}=3+2q$, $F_{4,2}=6+6q+2q^2$, $F_{5,2}=10+22q+10q^2$, $F_{6,2}=20+56q+56q^2$, $F_{7,2}=35+156q+210q^2+28q^3$, $F_{8,2}=70+370q+780q^2+196q^3+14q^4$ and $F_{9,2}=126+926q+2472q^2+1212q^3+126q^4$.

## Algebraicity for fixed $k$

Let $L_h,U_h,D_h$ be the $4^k$-square matrices of transitions at height $h$ with increments $0,+1,-1$, entries being sums of their weights. For $h\geq k+1$ all bit pairs are allowed and the potential descent test is always satisfied, since $h'\geq k>d$. This gives constant matrices $L_*,U_*,D_*$ in the high region.

Let $M_h$ be the matrix of generating series for walks starting and ending at $h$ and never falling below $h$, with beginning and ending memory indices and variable $z$ per step. First return decomposition gives
\[
 M_h=I+zL_hM_h+z^2U_hM_{h+1}D_{h+1}M_h .
\]
For $h\geq k+1$ vertical translation yields the same series matrix $M_*$, satisfying
\[
 M_*=I+zL_*M_*+z^2U_*M_*D_*M_* .
\]
This finite polynomial system with solution having constant matrix $I$ has Jacobian in its unknown entries equal to the identity at $z=0$, $M_*=I$. By the algebraic formal implicit function theorem, its entries are algebraic over $\mathbb Q(q,z)$. Recursing downwards for $h=k,\dots,0$ gives
\[
M_h=(I-z L_h-z^2 U_h M_{h+1}D_{h+1})^{-1}.
\]
The constant matrix is the identity, so each inverse exists formally and all entries remain algebraic. Summing the row of $M_0$ indexed by the two zero memories gives the desired algebraic series $\sum_{n\geq0}F_{n,k}(q)z^n$.

This solves the original recurrence question. The classical excedance encoding and the known $k=1$ distribution are credited; the local membership-window test gives the general width-$k$ result. The algebraicity statement is a consequence of the same proof, not another original question. Later related work on unrestricted width-$k$ descents, cyclic sieving and signed Eulerian polynomials concerns different distributions. Davis's separate question about unrestricted width-$k$ minus width-$(n-k)$ descents was answered by [Liu (2026)](https://doi.org/10.5281/zenodo.24729123) and is not claimed here.
