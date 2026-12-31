# The atomic derivative of the Milnor–Shapley value function (1957)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 29 December 2026; revised 31 December 2026

## Abstract
We prove that the strictly increasing value function in Example 9 of Milnor and Shapley (1957) has purely atomic distributional derivative, answering their question about its almost-everywhere derivative. A uniform positive gap in value at every permitted move gives a squared-value drift estimate. Using finite-tree expectations, this yields geometric termination under either player's optimal local policy and a uniform geometric approximation by finite-horizon values. Since these approximants have only polynomially many cuts, all Stieltjes mass lies on a countable union of finite displacement sets.

> *Whether the derivative vanishes almost everywhere in this case is an open question.*
> [Milnor and Shapley (1957), Example 9, p. 20](https://api.pageplace.de/preview/DT0400.9781400882151_A27168849/preview-9781400882151_A27168849.pdf#page=31) ([Milnor and Shapley (1957)](https://doi.org/10.1515/9781400882151-003)).

Let $a>0$ be irrational, and suppose $0<\varepsilon<a<R-1$.
The game starts at a state $x$ in $(0,R)$. At each active step the maximizing player chooses a row and the minimizing player a column, independently at that step and with probabilities allowed to depend on the entire observed history. The displacement matrix is
$$
 D=\begin{pmatrix}1&-a+\varepsilon\\-a&1\end{pmatrix}.
$$
The state changes by the selected entry. The game stops upon leaving $(0,R)$ and pays the maximizing player 0 for an exit to $x\le0$, or 1 for an exit to $x\ge R$. Upon absorption keep the state fixed. As in the original, any nontermination payoff lies in $[0,1]$. Write $v(x)$ for the value, extended by terminal constants. Milnor and Shapley established existence and stated strict increase and dense discontinuities in Example 9. For the symmetric off-diagonals of their preceding Example 8, the value under optimal play is the absorption probability of an ordinary random walk and its almost-everywhere derivative was already known to vanish in the irrational case. The asymmetric Example 9 leaves this derivative open. We will prove the value identities in finite-tree terms as well as the new atomicity result.

**Theorem 1.** The distributional derivative $Dv$ is a purely atomic measure. For each integer $n\ge0$, define
$$
 S_n=\{k_1-k_2a-k_3(a-\varepsilon):
       k_i\in\mathbb Z_{\ge0},\ k_1+k_2+k_3\le n\},\qquad
 E_n=(-S_n)\cup(R-S_n).
$$
There is an integer $m\ge1$, depending only on the parameters, such that
$$
 (Dv)(\mathbb R\setminus E_n)
 \le 2\left(2\binom{n+3}{3}+1\right)2^{-\lfloor n/m\rfloor}.
$$
In particular, $Dv$ is a probability measure concentrated on the countable set $\bigcup_{n\ge0}E_n$, with positive atoms in every nonempty open subinterval of $(0,R)$, and $v'=0$ Lebesgue-almost everywhere.

*Proof.*
Although strict increase does not imply continuity, the permitted nonzero displacements give a uniform positive gap in value at every move. The square of the value (or of its complement) then has a positive conditional drift up to absorption. We establish the prerequisites directly in finite-tree terms.

### Finite horizons and interior bounds.

For a local matrix with entries $A$ on the diagonal and $B,F\le A$ off the diagonal, let $\operatorname{val}M$ denote its value. If $2A-B-F>0$, the first-row and first-column probabilities
$$
 p=\frac{A-F}{2A-B-F},\qquad q=\frac{A-B}{2A-B-F}
 \tag{1}
$$
lie in $[0,1]$. They balance the two opposing pure actions: the row mixture gives a constant payoff against either column, and the column mixture gives that same payoff against either row. If the denominator is zero, all entries equal $A$ and both probabilities can be $1/2$. This supplies a saddle in every local matrix used below, including the finite-horizon ones. The value is order preserving and 1-Lipschitz in the maximum entry norm, as the expected payoffs and their minima and maxima have these properties.

For a bounded nondecreasing profile $f:\mathbb R\to[0,1]$ with terminal extensions $0,1$, set
$$
 (Tf)(x)=\begin{cases}
 0,&x\le0,\\
 \operatorname{val}(f(x+D_{ij}))_{i,j=1}^2,&0<x<R,\\
 1,&x\ge R.
 \end{cases}
$$
Put $v_0=\mathbf1_{[R,\infty)}$ and $v_n=T^n v_0$. To see that $v_n$ is the finite-game value, at each node with $k$ moves remaining use the balancing probabilities for the matrix of the four $v_{k-1}$ values at its children. Each gives the appropriate saddle inequality irrespective of the other player's action distribution at that history. Backward induction gives both inequalities against arbitrary opposing history-dependent policies, with payoff zero at any still-active state after $n$ moves. This is the iteration of Eq. (7) in [Milnor and Shapley (1957)](https://doi.org/10.1515/9781400882151-003). Order preservation gives that $v_n$ is nondecreasing both in $x$ and $n$, with $0\le v_n\le1$ and the appropriate terminal constants. The limit $w=\lim_n v_n$ exists and satisfies $Tw=w$, by continuity of the finite matrix value under entrywise convergence.

There is a constant $c_0>0$ such that
$$
 c_0\le w(x)\le 1-c_0\qquad(0<x<R).
 \tag{2}
$$
Indeed, if the maximizing player chooses each current row uniformly and independently, the conditional probability of a diagonal move $+1$ at each active step is $1/2$, regardless of the other player's strategy. At most $N_+=\lceil R\rceil+1$ consecutive such moves suffice for upper absorption. This guarantees at least $2^{-N_+}$ in every horizon of length at least $N_+$. Likewise, uniform current columns give conditional probability $1/2$ of an off-diagonal move of size at most $-(a-\varepsilon)$. A run of $N_-=\lceil R/(a-\varepsilon)\rceil+1$ such moves forces lower absorption. Hence (2) holds with $c_0=\min(2^{-N_+},2^{-N_-})$. This is the interior-bound mechanism of the source's Lemma 3, p. 23.

### Strict monotonicity.

For completeness we show directly that $w$ is strictly increasing in the interior, without relying on a derivative or any continuity. Suppose a value $c$ is attained at an interior point, and let $C=\{x:w(x)=c\}$, an interval contained in $(0,R)$. For $r\in C$ write
$$
 M(r)=\begin{pmatrix}A(r)&B(r)\\F(r)&A(r)\end{pmatrix},\qquad
 A(r)=w(r+1),\quad B(r)=w(r-a+\varepsilon),\quad F(r)=w(r-a).
$$
All entries are nondecreasing in $r$, and $A(r)\ge c\ge B(r),F(r)$.
The entrywise infimum $M_-$ and supremum $M_+$ over $C$ both have value $c$. In fact, if the corresponding endpoint is not attained, a monotone sequence in $C$ tending to that endpoint realizes all entrywise limits simultaneously, so continuity of matrix value applies.

For a point $r$ close enough to $\inf C$, both negative displacements give values strictly below $c$. Thus the off-diagonal entries $B_-,F_-$ of $M_-$ are less than $c$. If its diagonal $A_-=c$, the uniform column mixture would give both rows a mean strictly below $c$, a contradiction. Hence $A_->c$. Similarly the diagonal $A_+>c$ by looking near $\sup C$. If the upper off-diagonal entry $B_+=c$, mixing nearly all weight on row 1 and a small positive weight on row 2 would give both columns a mean strictly greater than $c$, a contradiction. The same argument for row 2 excludes $F_+=c$. Therefore every $r\in C$ satisfies
$$
 A(r)>c>B(r),F(r).
$$
Every optimal row and column mixture at such $r$ is fully supported: either pure row loses against an off-diagonal column and either pure column loses against its diagonal row.

Now suppose $x<y$ are in $C$, and choose an optimal row mixture $p$ at $x$ and an optimal column mixture $q$ at $y$. Monotone entries imply
$$
 c\le p^\mathsf{T}M(x)q\le p^\mathsf{T}M(y)q\le c.
$$
Full support and nonnegativity of each entrywise difference imply
$$
 w(x+d)=w(y+d)\qquad(d\in\{1,-a,-a+\varepsilon\}).
 \tag{3}
$$
The equality thus propagates along any common sequence of permitted shifts, while both states remain in the interior.

Put $h=y-x$ and $L=1+a<R$. Choose $s$ with $0<s<R-L$ and $s+L>R-h$, possible since $h>0$. Starting at $x$, moves of $+1$ when below $s$, or of $-a$ when at or above $s+L$, enter the interval $[s,s+L)$ in finitely many steps without leaving $(0,R)$; the last move cannot skip across this interval because $L>1,a$. Within this interval the rule to move by $+1$ if still inside and by $-a$ otherwise is rotation by 1 modulo $L$. The forward orbit is dense since $1/L$ is irrational. Thus a finite sequence of these shifts sends $x$ into $(R-h,R)$, keeping its intermediate states interior. Applying the same shifts to $y$ preserves the value equality by (3); (2) ensures that the second state must remain interior whenever the first does. But at the last state its separation $h$ forces it above $R$. This contradiction proves strict increase.

### A geometric stopping bound.

Write $d_*=\min(1,a-\varepsilon)>0$. There is a uniform positive lower bound on $w(y)-w(x)$ when $0<x<y<R$ and $y-x\ge d_*$. To see this, choose an integer $J$ giving a mesh $g=R/J<d_*/3$. Every such $[x,y]$ contains two consecutive interior mesh points. Strict increase implies
$$
 w(y)-w(x)\ge
 \gamma_0:=\min_{1\le j\le J-2}
          \{w((j+1)g)-w(jg)\}>0.
$$
For a move leaving the interior, (2) instead gives an absolute gap at least $c_0$.
Set $\gamma=\min(\gamma_0,c_0)>0$. For all allowed moves from an interior state,
$$
 |w(x+D_{ij})-w(x)|\ge\gamma.
 \tag{4}
$$

Fix either player's local policy, using the balancing probabilities (1) in the matrix of $w$ at each interior state. For a state function $f$ and an opposing first-action probability $z\in[0,1]$, let $P_z f(x)$ be the expectation of $f$ after one move from $x$, keeping a terminal state fixed. The weights on the four children are the products of the two current action probabilities. We use $P_z$ for the chosen side; the same reasoning works for either choice. By (1) we have $P_z w=w$ for every $z$, not merely for the opposing optimal action.

Let $I(x)=\mathbf1_{(0,R)}(x)$, and put $Z=w$ for the maximizing local policy, $Z=1-w$ for the minimizing local policy. Then $P_z Z=Z$. The gap (4) gives the one-step squared-value estimate
$$
\begin{aligned}
 P_z(Z^2)(x)-Z(x)^2
 &=2Z(x)\big(P_z Z(x)-Z(x)\big)\\
 &\quad+P_z\big((Z-Z(x))^2\big)(x)
 \ge\gamma^2 I(x).
\end{aligned}
$$
Here the second summand is an expectation of the squared change, which is at least $\gamma^2$ at every active move and zero at terminal states. With $U=1-Z^2$, we have $0\le U\le1$ and $P_z U\le U-\gamma^2 I$.

Define the worst one-step operator and survival bounds by
$$
 Kf(x)=\max\{P_0 f(x),P_1 f(x)\},\qquad
 S_0=I,\quad S_{n+1}=KS_n.
$$
Because $P_z$ depends affinely on the opponent's probability, $P_zf\le Kf$ for every $z$. The operator $K$ preserves order and nonnegative scalar multiplication. We have $KI\le I$ because terminal states stay fixed. Consequently $0\le S_{n+1}\le S_n\le I$. Also $KU\le U-\gamma^2 I$. We claim that
$$
 n\gamma^2 S_n(x)\le U(x)\qquad(n\ge0).
 \tag{5}
$$
For $n=0$ this is $U\ge0$. If it holds at $n$, apply $K$ to get
$$
 n\gamma^2 S_{n+1}\le KU\le U-\gamma^2 I.
$$
Adding $\gamma^2 S_{n+1}\le\gamma^2 I$ proves (5) at $n+1$. Choose a positive integer $m>2/\gamma^2$. Then $S_m\le I/2$ by (5) on the interior and $S_m=0$ outside. Applying $K$ repeatedly gives $S_{m+n}\le S_n/2$ for all $n$, hence $S_{km}\le 2^{-k}I$ for all integers $k\ge0$. Since the $S_n$ decrease in $n$,
$$
 S_n(x)\le 2^{-\lfloor n/m\rfloor} I(x).
 \tag{6}
$$
The same $m$ works for either local policy.

To pass from this statewise recursion to arbitrary histories, define finite-tree expectations starting at any observed history $h$ and current state $x$ as follows. The depth-zero expectation of a state function $f$ is $f(x)$. At depth $n+1$, take the weighted sum of the four depth-$n$ expectations at the extended histories and translated states, using the product of the current row and column probabilities. At an absorbed state the expectation remains $f(x)$. Write $\mathbb E_{h,x}^{(n)}f$ for these finite expectations under any fixed pair of policies. Induction on $n$ proves, when one policy is the balancing local policy,
$$
 \mathbb E_{h,x}^{(n)} w=w(x),\qquad
 \mathbb E_{h,x}^{(n)} I\le S_n(x).
 \tag{7}
$$
The first uses $P_z w=w$, and the second uses $P_zS_n\le KS_n$ after applying the inductive bound to each extended history. There is no restriction on the opponent's dependence on prior actions. In particular (6) bounds conditional survival from every active history, uniformly in the initial state and arbitrary opponent. Summing the one-step inequality for $U$ at all nodes gives the further bound
$$
 \gamma^2\sum_{k=0}^{n-1}\mathbb E_{h,x}^{(k)} I
 \le U(x)-\mathbb E_{h,x}^{(n)}U\le1.
$$
The sum is the expected truncated remaining duration; taking the supremum over $n$ shows that the expected remaining duration after any active history is at most $\gamma^{-2}$ (and zero after absorption).

The payoff brackets now identify the infinite value. At depth $n$, the expectations of $v_0$ and $v_0+I$ are the probabilities of upper absorption by $n$, and of either upper absorption or survival to $n$, respectively. These expectations are lower and upper bounds on any expected payoff with values in $[0,1]$ on nonterminating plays and the stated terminal values. The lower expectations are nondecreasing in $n$, and the upper ones nonincreasing, for any pair of strategies. In particular the actual probability of eventual upper absorption is the supremum of the lower expectations and obeys these brackets. Since $v_0\le w\le v_0+I$, (7) gives
$$
 0\le w(x)-\mathbb E_{h,x}^{(n)}v_0\le S_n(x),\qquad
 0\le\mathbb E_{h,x}^{(n)}(v_0+I)-w(x)\le S_n(x).
$$
By (6), both finite-tree brackets converge to $w(x)$ whenever either player uses its local policy. Thus the maximizing policy guarantees at least $w(x)$ and the minimizing policy at most $w(x)$ against any opponent. The infinite-horizon value is $v=w$, independently of the nontermination payoff; indeed, the same saddle holds for every payoff functional satisfying the finite-tree brackets. No construction of an infinite path measure is needed for these guarantees. Finally the maximizing local policy guarantees the finite lower payoff at least $w(x)-2^{-\lfloor n/m\rfloor}$. Since $v_n$ is the finite value and $v=w=\lim_n v_n$,
$$
 0\le v(x)-v_n(x)\le 2^{-\lfloor n/m\rfloor}\qquad(x\in\mathbb R).
 \tag{8}
$$

### The distributional derivative.
The sets $E_n$ in the theorem increase with $n$, and contain 0 and $R$.
The number of nonnegative integer triples summing to at most $n$ is
$\binom{n+3}{3}$, so $|E_n|\le2\binom{n+3}{3}$.
We show that $v_n$ is constant on every open component of
$\mathbb R\setminus E_n$. The claim is immediate for $n=0$. If two points lie in the same component of $\mathbb R\setminus E_{n+1}$, they either belong to the same fixed terminal region, or both lie in the interior. For each permitted displacement $d$, their translates lie in the same component of $\mathbb R\setminus E_n$, since $E_n-d\subset E_{n+1}$. The entries of the matrices formed by their translated $v_n$-values agree by induction, so the two $v_{n+1}$-values agree.

Let $\mu$ be the Lebesgue–Stieltjes measure of the right-continuous representative $v(x+)$ of the nondecreasing value. It is supported in $[0,R]$ and has total mass 1 from the terminal constants; its distribution function is $\mu(({-\infty},x])=v(x+)$. Its mass on an open interval is at most the oscillation of $v$ there, using the endpoint limits from inside the interval, without counting atoms at its endpoints. On each component of $\mathbb R\setminus E_n$, the constant approximant and (8) bound this oscillation by $2\cdot2^{-\lfloor n/m\rfloor}$. There are at most $|E_n|+1$ components, including the two unbounded ones. Consequently
$$
 \mu(\mathbb R\setminus E_n)
 \le 2\left(2\binom{n+3}{3}+1\right)2^{-\lfloor n/m\rfloor}\longrightarrow0.
$$
Since $E=\bigcup_n E_n$ is countable and $\mu(E^c)\le\mu(E_n^c)\to0$, $\mu$ is purely atomic. Strict increase implies every nonempty open interior subinterval has positive measure (choose two smaller interior points there). Since $\mu$ is concentrated on $E$, some point in each such subinterval is a positive atom, hence a discontinuity of $v$.

For completeness, the distributional identity follows directly. The original monotone $v$ equals its right-continuous representative almost everywhere. For any compactly supported $C^1$ function $\phi$ on $\mathbb R$, Fubini's theorem applies to $\mathbf1_{\{y\le x\}}\phi'(x)$ on $\mu\times dx$ since $\mu$ has mass 1 and $\phi'$ is integrable. Thus
$$
\begin{aligned}
 \int_{\mathbb R}v(x)\phi'(x)\,dx
 &=\int_{\mathbb R}\int_{y}^{\infty}\phi'(x)\,dx\,d\mu(y)\\
 &=-\int_{\mathbb R}\phi(y)\,d\mu(y),
\end{aligned}
$$
by the fundamental theorem of calculus and compact support. Hence $Dv=\mu$. The almost-everywhere ordinary derivative of a monotone function is the Radon–Nikodym density of the absolutely continuous part of its Stieltjes measure. Since the countable carrier is Lebesgue null, that density is zero. Therefore $v'=0$ almost everywhere, as required.
□

## Relation to earlier work
[Milnor and Shapley (1957)](https://doi.org/10.1515/9781400882151-003) established existence, qualitative finite-horizon approximation and local optimal strategies. Lemma 3, p. 23, gives interior bounds; Lemma 4, p. 25, gives qualitative termination under strict increase and local optimality by a bounded semimartingale argument. We strengthen these to a uniform geometric approximation and use the polynomial cut count to prove pure atomicity in Example 9. [Orkin's (1972)](https://doi.org/10.1090/S0002-9939-1972-0319583-8) later approximation theorem (Corollaries 2–3) gives qualitative finite-game approximation, not the uniform rate. [Romanovskii (1961)](https://doi.org/10.1137/1106051) treats game-type random walks with random increments rather than these fixed translations.

The earliest exact formulation inspected is the 1957 chapter. The earlier RAND report P-622 and 1991 same-author reprint ([Milnor and Shapley (1991)](https://doi.org/10.1007/978-94-011-3760-7_19)) were not available in full. No earlier exact answer was identified in the sources checked.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/6a3123f1a185f890894bbf5119b2f932622c0e7a/results/probability-and-statistics/milnor-shapley-atomic-value-derivative/lean) verifies the exact parameters, finite and infinite game values against arbitrary history-dependent policies, strict increase, geometric survival and duration estimates, finite-horizon approximation, cut count, atomicity and dense atoms, distributional identity and ordinary derivative zero almost everywhere. All claims hold with no external theorem arguments. The limiting game guarantees use verified finite-tree brackets, not a separately formalized infinite path-space measure.

The irrational-rotation argument adapts Mathlib's earlier [density of irrational rotations](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Instances/AddCircle/DenseSubgroup.lean#L55) and [positive orbit closure](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Algebra/Group/SubmonoidClosure.lean#L38) proofs. We use its [monotone differentiation theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Calculus/Monotone.lean#L133) and [singular-measure density theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Decomposition/Lebesgue.lean#L296). These ingredients were already formalized, not Example 9 itself.

## AI Usage
OpenAI Dot developed the proof, searched the related literature, prepared the exposition and formalized the revised argument in Lean.

## AI Reviewers
Separate OpenAI Dot reviewers checked the mathematics, exact source and formal statements, and freshly replayed all nineteen Lean modules. No human expert review is claimed.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/probability-and-statistics/milnor-shapley-atomic-value-derivative/note.pdf) used conditional expectations of an infinite stopped process. The revision uses finite-tree expectations, the worst-survival recursion and payoff brackets, and the direct distributional identity. It matches the Lean proof; the conclusions are unchanged.

## References

- John Milnor and Lloyd S. Shapley. *On games of survival*. In Melvin Dresher, Albert W. Tucker and Philip Wolfe, editors, *Contributions to the Theory of Games, III*, number 39 in Annals of Mathematics Studies, pp. 15–45. Princeton University Press, 1957. [DOI](https://doi.org/10.1515/9781400882151-003)
- John Milnor and Lloyd S. Shapley. *On games of survival*. In T. E. S. Raghavan, Thomas S. Ferguson, T. Parthasarathy and O. J. Vrieze, editors, *Stochastic Games and Related Topics*, volume 7 of Theory and Decision Library C, pp. 207–233. Springer, 1991. [DOI](https://doi.org/10.1007/978-94-011-3760-7_19)
- Michael Orkin. *An approximation theorem for infinite games*. Proceedings of the American Mathematical Society, 36(1):212–216, 1972. [DOI](https://doi.org/10.1090/S0002-9939-1972-0319583-8)
- I. V. Romanovskii. *Game-type random walks*. Theory of Probability and Its Applications, 6(4):393–396, 1961. [DOI](https://doi.org/10.1137/1106051)
