-2.8ex -0.8ex -.2ex 1.45ex .2exThe two questions Let $X_i$ be iid random
variables indexed by $\mathbb N^d$, $S_n=\sum_{i\le n}X_i$,
$|n|=\prod_j n_j$. Indlekofer and Klesov [@ik Theorem 2 and remark,
pp. 212--213] conjectured for arbitrary $D\subset\mathbb N^d$ that
integrability and $$\sum_{n\in D}\mathbb P(|X|\ge|n|)<\infty$$ are
equivalent to the restricted strong law $S_n/|n|\to\mathbb E X$ as
$|n|\to\infty$, $n\in D$. Their Conjecture 1 on p. 220 concerns
$D=\{(i,j):f(i)\le j\le g(i)\}$ with $f(x)\le x\le g(x)$: is
$A(t)=\#\{n\in D:|n|\le t\}$ pseudo-regularly varying, meaning
$\lim_{c\downarrow1}\limsup_{t\to\infty}A(ct)/A(t)=1$? Known results
concern function-boundary sectors and subclasses [@sector; @gk]; the
unrestricted conjectures are distinct. We do not claim priority over
inaccessible later monographs.

-2.8ex -0.8ex -.2ex 1.45ex .2exStrong law counterexample and
characterization Take $d=2$, $D=\{(2^a,2^b):a,b\ge0\}$, and nonnegative
$X$ with tail $$\mathbb P(X>x)=\frac1{(1+x)(1+\log(1+x))^2}.$$ It has
finite mean and the proposed sum over $D$ is finite, grouping $a+b=k$.
Yet for every fixed $M>0$, the independent events $X_{ij}>Mij$ have
divergent sum of probabilities: dyadic rectangles with total exponent
$k$ contain on the order of $(k+1)2^k$ variables and the individual tail
is at least a constant times $2^{-k}/(k+1)^2$. Borel--Cantelli implies
infinitely many such events almost surely. Round each $i,j$ up to dyadic
coordinates, obtaining $n\in D$ with $|n|\le4ij$. Then $S_n/|n|\ge M/4$.
Taking integer $M$ proves infinite limsup, refuting the general
sufficiency claim.

::: theorem
**Theorem 1**. *For any integrable iid law on $\mathbb N^d$ and
arbitrary $D$, let
$$E_D=\{a\in\mathbb N_0^d:D\cap\prod_j[2^{a_j},2^{a_j+1})\ne\varnothing\},
 \qquad N_a=2^{\sum_j a_j}.$$ Write $T_N$ for an ordinary sum of $N$ iid
centered variables of that law. The restricted strong law holds if and
only if $\sum_{a\in E_D}\mathbb P(|T_{N_a}|>\epsilon N_a)<\infty$ for
all $\epsilon>0$.*
:::

First consider a symmetric centered law. Define the disjoint blocks
$B_a=\prod_j I_{a_j}$ with $I_0=\{1\}$ and
$I_l=(2^{l-1},2^l]\cap\mathbb N$ for $l\ge1$. Choose one representative
$n_a$ in the occupied box; then $B_a\subset[1,n_a]$,
$b_a=|B_a|\ge2^{-d}N_a$ and $|n_a|<2^dN_a$. If the block probabilities
$\mathbb P(|\sum_{B_a}X_i|>\epsilon b_a)$ are not summable, independent
Borel--Cantelli gives infinitely many bad blocks almost surely. Flip
each entire block by an independent fair sign. The resulting field
remains iid symmetric. Conditional on the original field, for each bad
block the probability that the new sum at $n_a$ exceeds
$\epsilon b_a\ge\epsilon4^{-d}|n_a|$ in absolute value is at least
$1/2$: with other signs fixed, one of the two choices for that block has
this property. The conditional probability of infinitely many such
deviations is at least $1/2$, by taking decreasing unions of tails of
infinitely many events. This contradicts the assumed strong law for the
flipped field. Hence the block probabilities are summable for every
$\epsilon$. Partition an ordinary sum of length $N_a$ into at most $2^d$
equal-length independent sums of length $b_a$ to obtain the necessary
criterion.

For sufficiency, in an occupied dyadic box all partial sums are bounded
by the maximal rectangular sum up to the corner $(2^{a_j+1})_j$ of
volume $2^dN_a$. Iterating the symmetric Lévy maximal inequality in each
coordinate, regarding a coordinate slice as a random vector indexed by
other partial sums and equipped with the supremum norm, bounds its tail
by $2^d$ times the tail of the final sum of length $2^dN_a$. Split that
sum into $2^d$ independent ordinary sums of length $N_a$; the criterion
gives summability at every fixed normalized threshold. Borel--Cantelli
proves sufficiency.

For general centered integrable $X$, symmetrize by an independent iid
copy $X'$. If the strong law holds for $X$, it holds for $X-X'$. Weak
LLN of $X'$ gives
$\mathbb P(|T_N^X|>\epsilon N)\le2\mathbb P(|T_N^{X-X'}|>\epsilon N/2)$
for large $N$. Conversely the criterion for $X$ passes to $X-X'$ by the
triangle inequality. Its almost sure restricted strong law implies by
Fubini that there is a fixed copy path of sums $s'_n$ with
$(S_n-s'_n)/|n|\to0$ almost surely. The weak LLN for $S_n/|n|$ forces
the deterministic $s'_n/|n|\to0$, proving the strong law for $X$.

The original one-variable tail condition remains necessary for
integrable $X$: in the symmetric case, the largest increment of an
ordinary sum of length $N_a$ is bounded by twice the maximal partial
sum. Lévy's inequality and $N\mathbb P(|X|>\epsilon N)\to0$ bound
$N_a\mathbb P(|X|>\epsilon N_a)$ by a constant times the corresponding
ordinary-sum tail at a smaller threshold. For general laws the centered
tail passes through symmetrization with at most a constant and scaled
threshold, since an independent copy lies within $N_a/2$ of the origin
with probability tending to one. Each occupied dyadic box contains $N_a$
lattice points, each with volume at least $N_a$. Summing proves the
necessary condition.

-2.8ex -0.8ex -.2ex 1.45ex .2exSmooth boundary counterexample Set
$g(x)=x$. Fix a smooth nonnegative bump $\psi$ supported in $(0,2)$ and
bounded below on $[1/2,1]$ by a positive constant. Choose extremely
lacunary integers $J_k\to\infty$, put $L_k=J_k^{3/4}$ and
$h_k=J_k^{1/2}$, and define $$f(x)=x-\sum_k h_k\psi((x-J_k)/L_k).$$
Choose the supports disjoint and each new $J_k$ larger than the total
previous number of extra lattice pairs above the diagonal count. All
large $J_k$ give $f'>0$, $f(x)/x\to1$ and $f'(x)\to1$, with $f\le g$ and
$f(J_k)=J_k$.

At $t_k=J_k^2-1$ none of the new or future bump rows can contribute,
since $f$ is increasing and $f(J_k)=J_k$. Diagonal pairs and previous
extras give $A(t_k)\le2J_k$. At $T_k=(J_k+L_k+1)^2$, the rows between
$J_k+L_k/2$ and $J_k+L_k$ each admit at least a constant times $h_k$
extra integers $j\le i$. All these pairs have $ij\le T_k$. Thus
$A(T_k)\ge c_0 L_kh_k$ while $T_k/t_k\to1$. For every fixed $c>1$,
eventually $A(ct_k)/A(t_k)\ge c_1 J_k^{1/4}\to\infty$. This refutes the
second conjecture even under smooth strictly increasing near-identity
boundaries. -2.8ex -0.8ex -.2ex 1.45ex .2ex\*AI Usage OpenAI Dot
developed both counterexamples and the occupied-box strong law
criterion. -2.8ex -0.8ex -.2ex 1.45ex .2ex\*AI Reviewers Independent
mathematical and source review checked the exact original clauses,
sign-randomization argument, maximal inequality and smooth bump
construction.
