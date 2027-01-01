# The maximum directed girth of a pair-dominating graph (2016)

Note 127

Alexey Kravatskiy  
Research led by OpenAI Dot

First published 15 December 2026; revised 1 January 2027

We prove that the greatest directed girth of an $n$-vertex digraph in which every pair has a common predecessor is of order $\log_2\log_2 n$, answering a question of Korándi and Sudakov (2016). More generally, if every set of $k$ vertices has a common predecessor, the maximum girth lies strictly above $\log_k\log_2 n-3$ and at most $2\lceil\log_k\log_2 n\rceil$ whenever $k\ge2$ and $n\ge2^{k^6}$. The lower construction is oriented and uses finite lists of colors to prevent short directed cycles; the upper bound follows from Korándi and Sudakov's directed-power argument. These estimates determine the order of growth, not the leading constant.

A loopless directed graph has property $S_k$ if every $k$-set $X$ of vertices has a common predecessor outside $X$, that is, a vertex sending an arc to each member of $X$. Throughout $n\ge k\ge2$, so the same property holds for every nonempty set of at most $k$ vertices, by extending it to a $k$-set. Each vertex thus has positive indegree; following predecessors in a finite graph eventually repeats a vertex and yields a directed cycle. The directed girth is the least positive length of a directed cycle. We write $g_k(n)$ for the largest girth of an $n$-vertex digraph with $S_k$ when the class is nonempty. The corresponding maximum over oriented graphs, in which opposite arcs are prohibited, is denoted by $g_k^{\rm or}(n)$.

Balister and Bollobás [2] constructed triangle-free pair-dominating oriented graphs. Anbalagan et al. [1, proceedings Theorems 10–11] used Haight's additive-number-theoretic result to prove existence for arbitrary prescribed girth and domination parameter. Korándi and Sudakov report that this gives only a polylogarithmic lower bound in the iterated logarithm of $n$. Korándi and Sudakov [3, arXiv p. 3; journal p. 167] ask:

> How large can the girth be in an $n$-vertex digraph satisfying $S_2$?
>
> [Korándi and Sudakov, remark before Theorem 4 (2016)](https://arxiv.org/pdf/1602.01697v1#page=3)

Their Theorem 4 gives a double-logarithmic upper bound, crediting Eyal Lubetzky, Asaf Shapira and Benny Sudakov. We supply a matching order of growth from below.

**Theorem 1.** If $k\ge2$ and $n\ge2^{k^6}$, both $g_k(n)$ and $g_k^{\rm or}(n)$ are defined and each of the two values $g$ satisfies

$$
\log_k\log_2 n-3 < g \le 2\lceil\log_k\log_2 n\rceil. \tag{1}
$$

For $k=2$ the stated sufficient cutoff is $n\ge2^{64}$. For each fixed $k\ge2$, both maxima are $\Theta(\log_k\log_2 n)$.

The lower construction stores sets containing the colors reachable after directed walks of each short length. When a vertex is required to dominate $k$ others, its list at the next level needs room for at most $k$ times the previous list size; hence the successive powers of $k$. The exclusion in the arc rule prevents a return to a color in the target vertex's lists. This mechanism allows small girth to be excluded without making the graph too large.

*Proof.* Fix an integer $h\ge3$, and set $m=1+k+\cdots+k^h$.

**Color lists and arbitrary order.**

Take as vertices all sequences $(T_0(u),\ldots,T_{h-1}(u))$ of subsets of $[m]=\{1,\ldots,m\}$ with $|T_j(u)|=k^j$. The singleton $T_0(u)=\{c(u)\}$ is the color of $u$. Put $u\to v$ precisely if

$$
T_j(v)\subseteq T_{j+1}(u)\quad(0\le j<h-1),
 \qquad c(u)\notin\bigcup_{j=0}^{h-1}T_j(v). \tag{2}
$$

Consider a nonempty collection $X$ of at most $k$ vertices. For each $1\le j<h$, the union of their lists of level $j-1$ has at most $k^j$ elements. Enlarge it to a set $T_j(u)$ of size $k^j$. Independently choose $c(u)$ outside all the lists belonging to vertices in $X$. The number of excluded colors is at most

$$
k(1+k+\cdots+k^{h-1})=m-1,
$$

so this is possible. The resulting vertex sends an arc to each member of $X$, by (2). In particular it differs from every member of $X$, whose own color is excluded from selection.

If $u_0\to\cdots\to u_s$ is a directed walk of length $s<h$, repeated inclusion in (2) gives

$$
\{c(u_s)\}=T_0(u_s)\subseteq T_1(u_{s-1})\subseteq\cdots\subseteq T_s(u_0).
$$

The final arc $u_s\to u_0$ is therefore forbidden by (2). A positive closed walk of length at most $h$ would consist of just such a walk followed by this final arc, so no such closed walk exists. When $s=0$ or $s=1$ this also excludes loops and opposite arcs. The digraph is oriented, has $S_k$, and has directed girth greater than $h$. Its exact order is

$$
N(k,h)=\prod_{j=0}^{h-1}\binom{m}{k^j}
       =m\prod_{j=1}^{h-1}\binom{m}{k^j}. \tag{3}
$$

Every factor in (3) is positive and the zeroth factor is $m\ge k$. In particular the property is nonvacuous and the directed girth exists. The same conclusion holds on any $n\ge N(k,h)$ vertices by the blow-up method of Balister and Bollobás [2, author manuscript, p. 3] ([draft](https://www.memphis.edu/msci/people/pbalistr/pairdom.pdf#page=3)). Replace each original vertex by a nonempty independent set of copies, with total size $n$, and each original arc by all arcs in the same direction between the corresponding copy sets. A nonempty set of at most $k$ copies projects onto a nonempty set of at most $k$ original vertices, so a copy of a common predecessor of its projection is a common predecessor of the set. Any positive closed walk in the new graph projects to a positive closed walk of equal length in the old graph; none of length at most $h$ exists. The blow-up is still oriented.

**Counting the color lists.**

We need a bound on (3) exponential in $k^h$, rather than in $h k^h$. The following estimate avoids any asymptotic approximation to factorials. If $a,B$ are nonnegative integers, $B>0$, and $m\le Ba$, the binomial theorem gives

$$
\binom{m}{a} B^{-a}
 \le (1+B^{-1})^m \le \exp(m/B) \le e^a \le 4^a,
$$

where the first inequality is automatic if $a>m$ because then the binomial coefficient is zero. Thus

$$
\binom{m}{a}\le(4B)^a. \tag{4}
$$

For clarity, the elementary estimates on geometric sums that we will use are

$$
S_h=\sum_{j=0}^{h-1}k^j,\qquad
 A_h=\sum_{j=0}^{h-1}(h-j)k^j,\qquad
 S_h+1\le k^h,\quad A_h\le2k^h. \tag{5}
$$

Indeed, the bounds hold at $h=0$; the recurrences $S_{h+1}=S_h+k^h$ and $A_{h+1}=A_h+S_{h+1}$ preserve them because $2k^h\le k^{h+1}$. In particular $m=S_h+k^h\le2k^h$.

For the $j$-th term in (3) take $a=k^j$ and $B=2k^{h-j}$. Then $m\le Ba$, and $4B=8k^{h-j}\le k^{h-j+3}$ since $k\ge2$. Equations (4) and (5) now show

$$
N(k,h)\le \prod_{j=0}^{h-1}k^{(h-j+3)k^j}
 = k^{A_h+3S_h} \le k^{5k^h}. \tag{6}
$$

For $k=2$, this is at most $2^{2^{h+3}}$. For $k\ge3$, use $k\le2^k$ and $5k\le k^3$ in (6). In both cases we have the convenient uniform bound

$$
N(k,h)\le2^{k^{h+3}}. \tag{7}
$$

Now let $n\ge2^{k^6}$. Put $L=\lfloor\log_2 n\rfloor$ and $H=\lfloor\log_k L\rfloor$. These satisfy $H\ge6$, $k^H\le L<k^{H+1}$ and $L\le\log_2 n<L+1\le k^{H+1}$. Hence

$$
H\le\log_k\log_2 n<H+1.
$$

Choose $h=H-3\ge3$. Then $2^{k^{h+3}}=2^{k^H}\le n$. By (7) and the blow-up construction, an oriented graph of order $n$ has $S_k$ and girth at least $h+1=H-2>\log_k\log_2 n-3$. This proves the claimed lower bound, including the stated binary cutoff.

**Upper bound.**

For the other direction we give the directed-power argument of [3, Theorem 4], with explicit finite rounding and the general parameter $k$. Fix $r\ge1$ and $n\le2^{k^r}$, and suppose an $n$-vertex digraph $D$ with $S_k$ has girth greater than $2r$. A positive closed directed walk contains a simple directed cycle of no greater length: to see this, take a shortest positive closed subwalk, whose vertices before returning to the start cannot repeat. Thus $D$ has no positive closed walk of length at most $2r$.

On the same vertex set draw $x\to y$ when a directed walk of length exactly $r$ runs from $x$ to $y$ in $D$. This relation has no loop or opposite pair, since either would yield a positive closed walk of length $r$ or $2r$. It may therefore be completed to a tournament, orienting each missing pair arbitrarily.

Every nonempty set of at most $k^r$ vertices has a common predecessor in this tournament. To check this, prove by induction that every tuple of length $k^r$ can be reached from a single vertex by walks of length exactly $r$. Pad any smaller nonempty set by repetitions. For $r=0$ the unique entry is reached by a walk of length zero. For $r>0$, split the tuple into $k$ blocks of size $k^{r-1}$, and, by induction, find one vertex reaching every entry of each block by a walk of length $r-1$. These $k$ chosen vertices may repeat. Their nonempty set has size at most $k$, so choose a common predecessor in $D$. It reaches all entries by walks of length exactly $r$ and is adjacent to them in the tournament. It is not among the entries since the tournament has no loops.

In any tournament on $m$ vertices some vertex has indegree at most $(m-1)/2$, because the sum of all indegrees is $m(m-1)/2$. Choose such a vertex, place it in a dominating set, and remove it and all its outneighbors. Strictly fewer than $m/2$ vertices remain. Repeat on the induced tournament. If the starting number of vertices is at most $2^t$ and $t\ge1$, after $t$ steps strictly fewer than one vertex remains (or there were no vertices left earlier). Thus there is a dominating set of size at most $t$.

Apply this with $t=k^r$ to the tournament constructed from $D$. The dominating set is nonempty and cannot have a common predecessor: a member would require a loop, and every vertex outside it receives an arc from a vertex of the set, excluding the opposite arc. This contradicts the common-predecessor property just proved. Consequently the girth of $D$ is at most $2r$.

Finally set $r=\lceil\log_k\log_2 n\rceil$; the theorem's size assumption ensures $r\ge1$, and $n\le2^{k^r}$. This yields the upper bound in (1). There are only finitely many possible arc relations on $n$ labeled vertices; the oriented lower construction proves nonemptiness, so both extrema are attained. Since $\log_k\log_2 n\ge6$ in the stated range, (1) gives explicit eventual multiplicative bounds

$$
\tfrac12\log_k\log_2 n\le g\le4\log_k\log_2 n.
$$

This completes the proof of the theorem and its order-of-growth assertion. ◻

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/357d1268a6baf1b2ed12b89eb1d3a059d07b4765/results/graph-theory/pair-dominating-girth/lean) verifies the actual finite digraphs, the color-list cardinality and construction, the blow-up to every larger order, and the absence of short closed walks and cycles. It also verifies the upper bound with an integer walk length, the counting and logarithmic estimates, the attained maxima for both graph classes, and the explicit order-of-growth bounds. All twelve modules were independently replayed and the sixteen reported conclusions use only standard Lean axioms. No unproved mathematical theorem is an additional input. Earlier PaperLib formalizations supply the generic [closed-walk cycle extraction](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/Digraph/CyclePacking.lean#L540), [tournament degree averaging](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/Digraph/TournamentDomination.lean#L132), and [domination–paradoxical equivalence](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/Digraph/MajorityTournament/Domination.lean#L357); the related [greedy bound](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/Digraph/TournamentDomination.lean#L334) concerns an out-image omitting at most one vertex. These are separate ingredients, not the present construction, and are not imported here. The revised finite binomial count replaces the first version's factorial and infinite-series estimates, giving the uniform constant $3$ on the stated range.

## AI Usage

OpenAI Dot developed the color-list construction, proved the lower bound, revised the finite counting and upper-bound presentation, and developed the Lean formalization. Alexey Kravatskiy directed and curated the work.

## AI Reviewers

Separate AI reviewers checked the source question, mathematical proof, prior results and the formal correspondence, independently replaying the modules. This is not human peer review.

## Revision history

The original construction is retained, with a finite binomial count giving a uniform lower constant and explicit integer rounding, attainment and closed-walk details. Both graph classes and the original order-of-growth result are preserved. [Previous version](https://github.com/alexlegeartis/MathNotSlop/blob/8f1cf23b2755caefd39057f6e96e5ac9d9cc7645/results/graph-theory/pair-dominating-girth/note.pdf).

## References

[1] Yogesh Anbalagan, Hao Huang, Shachar Lovett, Sergey Norin, Adrian Vetta and Hehui Wu. Large Supports are Required for Well-Supported Nash Equilibria. *Approximation, Randomization, and Combinatorial Optimization. Algorithms and Techniques (APPROX/RANDOM 2015)*, LIPIcs, 40:78–84, 2015.  
[doi:10.4230/LIPIcs.APPROX-RANDOM.2015.78](https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2015.78) · [arXiv:1504.03602v1](https://arxiv.org/abs/1504.03602v1)

[2] Paul Balister and Béla Bollobás. Pair dominating graphs. *European Journal of Combinatorics*, 27(2):322–328, 2006.  
[doi:10.1016/j.ejc.2004.04.016](https://doi.org/10.1016/j.ejc.2004.04.016)

[3] Dániel Korándi and Benny Sudakov. Domination in 3-tournaments. *Journal of Combinatorial Theory, Series A*, 146:165–168, 2017.  
[doi:10.1016/j.jcta.2016.09.004](https://doi.org/10.1016/j.jcta.2016.09.004) · [arXiv:1602.01697v1](https://arxiv.org/abs/1602.01697v1)
