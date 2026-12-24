# Questions and scope

O’Neill and Verstraëte study $k$ families
$\mathcal A_j=\{A_{j,i}\subseteq[n]:i\in[m]\}$, with restrictions on
$|\cap_j A_{j,i_j}|$. Their Conjecture 2 asks whether nonzero residue
modulo a prime $p$ precisely for tuples of distinct indices entails
$m=O(n^{(p-1)/\lfloor k/2\rfloor})$. Problem 1 asks whether any matrix
over $\mathbb F_p$ with rows indexed by $k$-sets, columns by
$(n-k)$-sets, and nonzero entries precisely for inclusions has rank
$\Omega(n^{k/(p-1)})$. We prove both assertions.

Their Conjecture 1 asks whether the even-residue condition precisely
when at least $t$ indices are distinct, $2t-2>k$, forces
$m=O(n^{1/\lfloor k/2\rfloor})$. Dong, Ouyang and Wei’s single-family
theorem already implies a negative answer at $(k,t)=(6,5)$ by taking the
same family in every role. The extension here classifies the growth
exponent for every cross threshold and arbitrary role-specific residue
profile; we do not claim the first refutation of Conjecture 1.

# The partition-profile theorem

Write $\Pi_k$ for the partitions of $[k]$, ordered by refinement, and
$\rho(i)$ for the equality partition of a tuple $i\in[m]^k$. Given
$f:\Pi_k\to\mathbb F_p$, let $N_f(m)$ be the least ground-set size
permitting distinct sets within each role and intersections with residue
$f(\rho(i))$. Expand uniquely
$$f(\rho)=\sum_{\sigma\preceq\rho}c_\sigma,\qquad
 c_\sigma=\sum_{\tau\preceq\sigma}\mu(\tau,\sigma)f(\tau).$$ For a
partition $\sigma$, let $b(\sigma)$ count non-singleton blocks. If $f$
is nonconstant, put $d=\max_{c_\sigma\ne0}b(\sigma)$. Then
$$\boxed{N_f(m)=\Theta_{k,p,f}(m^d).}$$ For a constant profile,
$N_f(m)=\Theta_k(\log m)$ as $m\to\infty$ (with $p$ fixed).

#### Upper bound.

For a partition $\sigma$ and a choice of one label in $[m]$ per
non-singleton block, introduce $c_\sigma$ ground elements, interpreted
as a residue representative in $[0,p-1]$. Each belongs to the set of a
role if that role’s label agrees with its block label, or
unconditionally for singleton roles. Exactly one assignment contributes
whenever $\sigma\preceq\rho(i)$, and none otherwise. Sum over
partitions. Distinctness within a role follows by adding its own private
binary label elements, absent from every other role; $k\ge2$. This uses
$O(m^d+\log m)$ elements. For constant $f$, the upper bound is
$O(\log m)$ and the lower bound follows from distinctness.

#### Lower bound.

The tensor $f(\rho(i))$ is a sum of $n$ products of Boolean membership
functions, one per ground element. Every matrix flattening consequently
has rank at most $n$. Choose $\pi$ with $c_\pi\ne0$, $b(\pi)=d$,
minimizing the number of roles contained in its non-singleton blocks.
Reserve distinct labels for singleton roles. Give each of the $d$
remaining blocks a disjoint pool of $L=\lfloor(m-s)/d\rfloor$ labels,
where $s$ counts singleton roles. Take one representative per block on
the row side with label $x_h$, and the rest on the column side with
common label $y_h$; all coordinates independently range over the pools.

The induced partition always refines $\pi$. In the $h$-th block it is
intact exactly when $z_h=\mathbf1_{x_h=y_h}=1$. In the expansion of $f$,
any contributing partition refines $\pi$, and its indicator is a
monomial in the $z_h$. A monomial containing all $d$ variables must join
each representative to another role, so its partition has at least $d$
non-singleton blocks. More than $d$ implies zero coefficient. Exactly
$d$ implies one non-singleton block in each block of $\pi$; a strict
refinement then has fewer roles in non-singleton blocks and zero
coefficient by minimality. The coefficient of $z_1\cdots z_d$ is
therefore $c_\pi$.

The corresponding $L^d$-square matrix is a sum of tensor products of
$I_L$ and the all-ones matrix $J_L$. The leading product is
$c_\pi I_L^{\otimes d}$. On the tensor power of the zero-sum subspace of
$\mathbb F_p^L$, every other term vanishes and the leading term is
invertible. No decomposition of the zero-sum space from the constants is
needed. The rank is at least $(L-1)^d$, proving the lower bound.

# Complete binary thresholds

For $f(\rho)=\mathbf1_{|\rho|<t}$ over $\mathbb F_2$, the coefficients
for a partition with $b\ge1$ non-singleton blocks and $\ell$ total
blocks are $$c_\sigma=\sum_{j=0}^b\binom bj\mathbf1_{\ell+j<t}
       =\binom{b-1}{t-1-\ell}\pmod2,$$ with binomial coefficients
outside their range zero. Indeed the Möbius value for merging $r$ blocks
is $(-1)^{r-1}(r-1)!$, so only one- and two-block splits survive modulo
two. Each non-singleton block of size $a$ has an odd number $2^{a-1}-1$
of unordered two-block splits. The truncated Pascal sum gives the
formula. A partition with $b$ non-singleton blocks and $\ell$ total
blocks exists precisely when $b\le\ell\le k-b$. Thus the sharp maximum
family size is $\Theta(n^{1/d(k,t)})$, where
$$d(k,t)=\max\left\{b:\ \begin{array}{l}
 1\le b\le\lfloor k/2\rfloor,\quad b\le \ell\le k-b\text{ for some }\ell,\\
 \binom{b-1}{t-1-\ell}\text{ is odd}
 \end{array}\right\}.$$ This recovers $d=\lfloor k/2\rfloor$ for $t=k$
and $d=t-1$ for $2t-2\le k$. For $(6,5)$ the coefficient for $b=3$
vanishes and $b=2,\ell=4$ has nonzero coefficient, so $\Theta(n^{1/2})$
replaces $O(n^{1/3})$. The latter refutation is not new: the one-family
profile $(1,1,1,1,0,0)$ also follows from .

# Prime support and the two positive answers

For a matrix $M$ of rank $R$ over $\mathbb F_p$, the entrywise $(p-1)$st
power is its binary support matrix. Expand a rank-one factorization of
$M$ to see that the support rank is at most $\binom{R+p-2}{p-1}$; if the
factorization uses $n$ Boolean rank-one terms, idempotence improves this
to $\sum_{j=1}^{p-1}\binom nj$. Meanwhile $(J_L-I_L)^{\otimes r}$ has
rank at least $(L-1)^r$ on the zero-sum tensor subspace, since each
factor acts as $-I$ there.

For Conjecture 2, set $r=\lfloor k/2\rfloor$ and $e=k-2r$. Pair one row
role and one column role in $r$ disjoint label pools of size
$L=\lfloor(m-e)/r\rfloor$; if $e=1$, fix the last role to a reserved
label. All labels are distinct exactly when every paired coordinate
differs. The support of the restricted intersection matrix is
consequently $(J_L-I_L)^{\otimes r}$ and its factorization uses $n$
Boolean rank-one terms. Hence $$(L-1)^r\le\sum_{j=1}^{p-1}\binom nj,
 \qquad m=O_{k,p}(n^{(p-1)/r}).$$ For Problem 1, use $k$ disjoint pools
of size $L=\lfloor n/k\rfloor$, choose a row $K$ and a column complement
$[n]\setminus L'$ by one label per pool. The inclusion condition is
precisely that the paired choices differ in each coordinate. If $R$ is
the rank of the full weighted matrix, the support of this submatrix
yields $$(L-1)^k\le\binom{R+p-2}{p-1},
 \qquad R=\Omega_{k,p}(n^{k/(p-1)}).$$ Both answers apply to every
stated prime; no matching odd-prime sharpness, leading constants, or
Conjecture 3 is asserted. Classical ingredients are partition Möbius
inversion and entrywise rank powers. The original $k=2$ proof credits
Füredi and Sudakov; the cross-role product-support construction bypasses
a full incidence-rank formula.

# AI Usage

OpenAI Dot’s research agent derived the partition-profile classification
and both prime-support bounds.

# AI Reviewers

An independent OpenAI Dot review checked the exact source questions,
tensor restriction and partition coefficients, and explicitly credited
the 2026 prior one-family refutation.

Part of SLOP: Small and Large Open Problems in Mathematics with AI at
scale.
