#### Original question.

Patkós, *Saturation games*, Fourth Emléktábla Workshop (2012), p. 30, Open Problem 1, asked (Patkós 2012):

> Try to determine the asymptotics of $s(X,\mathcal I_{n,k})$ when $k$ is fixed and $n$ tends to infinity.

Two players alternately choose new $k$-subsets of $[n]$, keeping the chosen family intersecting. Rush minimizes and Tardy maximizes the total number chosen when no move remains; the source defines both starting versions. Patkós and Vizer (Patkós and Vizer 2014), Theorem 1.1, give upper and lower exponent bounds and record the exact $k=2$ values. We compute the fixed-$k$ asymptotics in both versions, not their later uniform-in-$k$ Conjectures 3.1 and 3.2 or the nonuniform Sperner game.



**Theorem 1**. *Fix $k\ge1$, put $B=\binom{2k}{k}$, and let $M$ be the least power of two strictly greater than $k$. For each player $t$ and residue $r$ modulo $M$, the procedure below computes a polynomial $P_{t,r}$ and a common threshold $N(k)$ such that the optimal score with $t$ starting is $P_{t,r}(n)$ whenever $n\ge N(k)$ and $n\equiv r\bmod M$. Each polynomial has degree at most $k-1$ and leading coefficient $a/d!$ for some positive integer $a$, where $d$ is its degree.*



#### Hull and neutral moves.

For a family $\mathcal U$ of $k$-sets write $I(\mathcal U)$ for the $k$-sets intersecting every member. At a legal position $\mathcal F$, let $H=I(\mathcal F)$ and $J=H\cap I(H)$. Then $\mathcal F\subseteq J$. A move in $J$ leaves $H$ unchanged; call it neutral. Each move $A\in H\setminus J$ is unplayed and replaces $H$ by a strict subset $H'=H\cap I(\{A\})$; call it structural. All members of $J$ stay in $J'=H'\cap I(H')$, and $A\in J'\setminus J$. Thus the number $q=|J|-|\mathcal F|$ of unused neutral moves decreases by one on a neutral move and becomes $q+g$ on a structural move, where $g=|J'|-|J|-1\ge0$. The actual neutral selections have no other effect on future play: previously chosen sets remain safe and cannot be structural candidates. Formally $(H,q,t)$ gives the structural menu, whether a neutral move is possible, and all updated states, so it determines the minimax values. If $H=J$, the terminal score is $|H|$ regardless of the turn or unused count.

#### Bounded structural histories.

Let $A_i$ be the successive structural moves and $B_i$ a set in the preceding hull disjoint from $A_i$. Then $A_i\cap B_i=\varnothing$ and $A_i\cap B_j\ne\varnothing$ for $i<j$. Assign distinct real parameters $u_x$ and vectors $(1,u_x,\ldots,u_x^{2k-1})$ to the coordinates. The matrix whose $(i,j)$ entry is the determinant of the vectors on $A_i$ followed by those on $B_j$ is triangular with nonzero diagonal, by the Vandermonde determinant. It factors through the exterior pairing on $\bigwedge^k\mathbb R^{2k}$ and hence has rank at most $B$. Thus all structural histories have length at most $B$.

At any history $h$ keep the union $S$ of its structural choices, of size $s\le kB$. A type is its intersection $T$ with $S$, of size at most $k$. For $n\ge kB+2k$, every type has multiplicity $\binom{n-s}{k-|T|}$. Hull types $\mathcal A_h$ are those meeting each structural choice. Safe types $\mathcal C_h$ are those $T\in\mathcal A_h$ meeting every $U\in\mathcal A_h$: if $T$ and $U$ are disjoint, their outside parts can be filled disjointly, since at least $2k$ coordinates are outside $S$. The structural menu is $\mathcal A_h\setminus\mathcal C_h$. Give a representative of each new type the next $k-|T|$ fresh labels; permutations outside $S$ preserve its successor hull and counter. No labels belonging only to played neutral moves are needed, as those moves are never structural. The resulting finite tree depends only on $k$. Every structural-only branch is an actual legal history on a universe of at least $kB+2k$ elements, so the tree has depth at most $B$.

Define $$H_h(X)=\sum_{T\in\mathcal A_h}\binom{X-s}{k-|T|},\qquad
 J_h(X)=\sum_{T\in\mathcal C_h}\binom{X-s}{k-|T|}.$$ Use $H_h$ as the terminal payoff; the gain on $h\to h'$ is $g_{h,h'}=J_{h'}-J_h-1$. It is nonnegative at all sufficiently large integers, and hence constant nonnegative or tending to positive infinity. At a terminal node the history is nonempty for $n\ge2k$, so all hull types have size at least one and $H_h$ has the asserted leading coefficient.

#### Collapsing neutral moves.

Fix $n$ and write $m_h(q),w_h(q)$ for the two values, with Rush and Tardy respectively to move. Define the same recursions also at unrealizable nonnegative $q$. At a nonterminal node let $$A(q)=\min_{h\to h'}w_{h'}(q+g_{h,h'}(n)),\qquad
 C(q)=\max_{h\to h'}m_{h'}(q+g_{h,h'}(n)).$$ The values at zero are $A(0),C(0)$. For $q\ge1$ they are $$m_h(q)=\min(A(q),w_h(q-1)),\qquad
 w_h(q)=\max(C(q),m_h(q-1)).$$ If all children are two-periodic for $q\ge b$, so are $A,C$ there, since gains are nonnegative. For $q\ge b+2$, substitute twice. For each parity the maps from the preceding same-parity value to the next have fixed forms $\min(a,\max(c,x))$ or $\max(c,\min(a,x))$, both idempotent (clipping to an interval or constant). Hence the parent is two-periodic for $q\ge b+2$. The terminal values are constant. This gives a common threshold $D=2B$ by induction.

#### The finite calculation.

Keep $q=0,\ldots,D+1$. Reduce larger structural successor counters to $D$ or $D+1$ according to parity. At retained counters perform neutral transitions literally to $q-1$. Edges either reduce the counter at the same node or move down the structural tree. Constant gains are handled by ordinary arithmetic. A divergent gain eventually pushes every successor counter above $D$; only its parity is needed. Each term $\binom{n-s}{j}$ with $j\le k$ has period $M$ modulo two in $n$, because $(1+z)^M=1+z^M$ over $\mathbb F_2$. Thus gains have known parity on each residue.

For each residue and each player, run the finite recurrence with the terminal polynomials as values, comparing them by the leading nonzero coefficient of their difference. This chooses one terminal polynomial at every state. The roots are the two values at the empty history and $q=0$. An explicit common threshold is any integer larger than $kB+2k$ and Cauchy root bounds for all nonzero terminal polynomial differences and all $g_{h,h'}-(D+2)$ with nonconstant $g_{h,h'}$. Beyond that threshold every comparison and divergent-gain reduction holds. The finite state count therefore depends only on $k$ even when a run consists of many ambient moves. For $k=2$, the known outcomes are $3$ with Rush starting and $n-1$ with Tardy starting, for $n\ge4$ (Patkós and Vizer 2014).

#### AI Usage.

OpenAI Dot developed the hull reduction, the finite calculation, and the mathematical proof and manuscript. The determinant step uses the classical skew set-pairs method.

#### AI Reviewers.

A separate OpenAI Dot review independently checked the source scope, the safe-counter state, the triangular rank argument, and the parity and polynomial-threshold proofs.





Patkós, Balázs. 2012. “Saturation Games.” In *Fourth Emléktábla Workshop: Positional Games, Contributed Problems*, 30. <https://www.renyi.hu/~emlektab/emlektabla4problems.pdf#page=32>.





Patkós, Balázs, and Máté Vizer. 2014. “Game Saturation of Intersecting Families.” *Central European Journal of Mathematics* 12 (9): 1382–89. <https://doi.org/10.2478/s11533-014-0420-3>.




