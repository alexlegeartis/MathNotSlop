# The question

A random ranked sequence $p=(p_i)$ with $p_i\ge0$, $\sum_i p_i\le1$ induces its structural law $$F=\mathbb E\left[\sum_i p_i\delta_{p_i}+(1-\sum_i p_i)\delta_0\right].$$ The mass at zero corresponds to dust. Pitman’s structural-distribution question, attributed to his 1992 report by Pitman and Yor , is stated in his 2002 report and final 2006 book as follows:

> What is a necessary and sufficient condition for a probability distribution $F$ on $[0,1]$ to be a structural distribution? [Pitman (2002), p. 43, Exercise 5](https://www.stat.berkeley.edu/~pitman/621.pdf#page=43).

The proper-frequency convention requires $F(\{0\})=0$.

# A finite flow criterion

For an integer $m\ge1$, let $B_j=[j/m,(j+1)/m)$ for $1\le j<m$, $B_m=\{1\}$, and $$b_j=\int_{B_j}\frac1x\,F(dx).$$ Construct a directed acyclic graph on vertices $0,1,\ldots,m$ and a sink $*$. Include arcs $r\to r+j$ labelled $j$ for $j\ge1$, $r+j\le m$, and an unlabelled stopping arc $r\to *$ from each $r$.

<div class="theorem">

The law $F$ is structural (possibly with dust) if and only if for every dyadic $m$ there is a nonnegative unit flow from $0$ to $*$ whose total flow on arcs labelled $j$ is $b_j$ for each $j$. For proper structural laws add $F(\{0\})=0$.

</div>

If a ranked sequence realizes $F$, round each mass down to the grid. The counts $N_j=\#\{i:\lfloor mp_i\rfloor=j\}$ satisfy $\sum jN_j\le m$ and $\mathbb E N_j=b_j$. Reading the rounded masses as successive jumps gives a random path and hence a feasible expected unit flow. Conversely decompose a feasible flow into a probability distribution on paths; each path gives a decreasing sequence of masses $j/m$ with total at most one. Fill the missing mass with dust. These sequences have structural law $$F_m=\sum_{j=1}^m(j/m)b_j\delta_{j/m}
 +\left(1-\sum_{j=1}^m(j/m)b_j\right)\delta_0 .$$ For $x>0$ put $r=\lfloor mx\rfloor/m$. Moving $x$ to $r$ with probability $r/x$ and to zero otherwise (and fixing zero) couples $F$ to $F_m$. Its cost at $x$ is $(x-r)(1+r/x)\le2/m$, so $W_1(F,F_m)\le2/m$. The ranked simplex $\Delta=\{1\ge p_1\ge p_2\ge\cdots\ge0,\ \sum p_i\le1\}$ is compact in product topology. Its structural-law map is continuous: for continuous $f$, the tail after $k$ terms of $\sum p_i(f(p_i)-f(0))$ is bounded uniformly by the modulus of continuity $\omega_f(1/(k+1))$. Laws on $\Delta$ are sequentially compact, so a subsequential limit of the rounded partition laws realizes $F$. Moreover $F(\{0\})=\mathbb E(1-\sum p_i)$, which establishes the proper-frequency case.

#### Scalar inequalities.

Equivalently, for all nonnegative integer vectors $c=(c_1,\ldots,c_m)$ require $$\sum_j c_jb_j\le K_m,\qquad
 K_s=\max(0,\max_{1\le j\le s}(c_j+K_{s-j})),\quad K_0=0.$$ The finite knapsack recurrence gives the support function of the convex hull of feasible integer counts. Finite-dimensional separation proves sufficiency: negative coordinates of a separating vector can be set to zero without increasing the support function, as counts on these coordinates may be zeroed; then approximate by rational weights and scale. The convex hull of counts is exactly the projected flow polytope. In particular $F=\tfrac12\delta_{2/5}+\tfrac12\delta_{3/5}$ is not structural: at $m=8$, $b_3+b_4=25/12>2$ but any path includes at most two labels from $\{3,4\}$.

# Distance to the structural set

Let $\mathcal S$ be the compact set of structural laws including dust, and $\mathcal S_m\subset\mathcal S$ the grid flow polytope. The weighted rounding coupling above gives $\sup_{G\in\mathcal S}\operatorname{dist}(G,\mathcal S_m)\le2/m$ in $W_1$. Let $\bar F_m$ be the ordinary floor pushforward, so $W_1(F,\bar F_m)\le1/m$. Compute $d_m=\min_{G\in\mathcal S_m}W_1(\bar F_m,G)$ by the flow LP with additional absolute-value slacks for the grid cumulative-distribution difference. The triangle inequality, a nearest structural law and its rounded version show $$\max(0,d_m-3/m)\le\operatorname{dist}(F,\mathcal S)\le d_m+1/m.$$ Each LP has $O(m^2)$ variables, with ordinary polynomial-size rational input if the bin quantities are supplied exactly. The criterion is not a finite-time exact membership algorithm for arbitrary continuum distributions.

# Related Work

[Pitman (2002), p. 43](https://www.stat.berkeley.edu/~pitman/621.pdf#page=43); [Pitman (2006), Exercise 2.3.5](https://www.stat.berkeley.edu/~aldous/206-Exch/Papers/pitman_CSP.pdf#page=50); [Pitman–Yor (1996), p. 3](https://doi.org/10.1214/EJP.v1-4).

Pitman and Yor  (1996, p. 3) attribute the problem to Pitman’s 1992 report and give a weighted-tail necessary condition and a sufficient condition for a decreasing weighted density. Pitman’s 2002 report and 2006 book  explicitly pose the general question. Kingman’s paintbox correspondence and compactness of the ranked simplex are classical inputs. The finite flow and count rounding give an explicit test and quantitative certificate using only the one-dimensional candidate distribution. Searches of the question, structural-distribution characterizations, flow and knapsack formulations through December 2026 found special cases, not this exact general criterion; no absolute priority claim is made.

# AI Usage

OpenAI Dot developed the flow criterion, proof and distance bounds, checked the literature and prepared the note.

# AI Reviewers

An independent OpenAI Dot review checked the exact question, flow equivalence, compactness limit and all bounds. No formal proof or external referee is claimed.
