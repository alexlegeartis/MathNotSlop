-2.8ex -0.8ex -.2ex 1.45ex .2exQuestions and answer Let $X_n$ count
distinct standardized subsequences of a uniformly random permutation of
$[n]$, including the empty subsequence. Conjecture 2.1 of Fokuoh's 2018
thesis [@fokuoh p. 18] asks whether $(\mathbb E X_n)^{1/n}\to2$. The
stronger near-perfect packing conjecture was posed in [@allen Eq. (5)];
its negative answer is already known from Féray, as cited in [@borras].
The first version of [@borras] asks explicit questions about the exact
mean, variance and limit law, but its asserted lower bound was withdrawn
in March 2026. Fokuoh's Chapter 4 counts one-point switches, called Type
A replications; our proof uses a global control of all other collisions.
The Poisson behavior for local bonds at distance $(1,1)$ also has
precedents [@homberger].

::: theorem
**Theorem 1**. *Let $K_{ab}$, $a,b\ge1$, be independent Poisson
variables of mean two. Then $$\frac{X_n}{2^n}\ \xrightarrow{d}\ 
 Z=\prod_{a,b\ge1}(1-2^{-a-b})^{K_{ab}},$$ with convergence of all
positive moments. In particular $$\mathbb E X_n\sim e^{-2}2^n,\qquad
 \operatorname{Var}X_n\sim e^{-4}(e^{2/9}-1)4^n.$$ For every sequence
$k/n\to p\in(0,1)$, the distinct length-$k$ count $X_{n,k}$ satisfies
the joint limit, including any finite collection of such proportions,
$$\frac{X_{n,k}}{\binom nk}\ \xrightarrow{d}\ 
 Z_p=\prod_{a,b\ge1}\big(1-p(1-p)^{a+b-1}\big)^{K_{ab}},$$ using the
same Poisson variables, with $\mathbb E Z_p=\exp(-2(1-p)/p)$ and
$\operatorname{Var}(Z_p)/(\mathbb E Z_p)^2=\exp(2(1-p)^2/(2-p)^2)-1$.*
:::

-2.8ex -0.8ex -.2ex 1.45ex .2exA global collision bound Represent the
random permutation by two independent uniform total orders on $n$
labels. Two subsets $S,T$ have identical standardized pattern if and
only if the unique order-preserving bijection $S\to T$ for the first
order also preserves the second. Its directed graph consists of $f$
fixed loops and $r\ge1$ disjoint directed paths of lengths $\ell_i\ge1$,
plus unused vertices. No nontrivial directed cycle is possible since the
bijection preserves order. Let $a_j$ count paths of length $j$, and put
$d=\sum_i(\ell_i-1)$, $h=f+2r+d$. Then $|S|=|T|=h-r$, and the number of
labelled graphs with specified multiplicities is
$(n)_h/(f!\prod_j a_j!)$, where $(n)_h=n!/(n-h)!$.

For a fixed graph, call a total order compatible if the arrows preserve
that order. Every path is monotone in a compatible order (consecutive
arrows preserve their inequality). No fixed vertex can be between the
endpoints of a path, since an arrow crossing that vertex would violate
preservation relative to its loop. Each path is therefore wholly within
a gap between consecutive fixed points. At a cut of a total order,
active paths cannot have opposite orientations: their arrows would have
sources on opposite sides and targets in reverse order. Within a gap, a
sweep in increasing order uses a first-in-first-out queue of unmatched
sources for positive paths (unmatched targets for negative paths, using
the inverse bijection). An opening inserts the first vertex of a path, a
middle consumes the head and appends its next vertex, and a closing
removes the head. The order-preserving property forces the first
unmatched source to match the first available target; hence the
reconstruction is unique.

Consequently a compatible order is specified by the permutation of fixed
points, the permutation of paths in order of opening, their weak
composition among $f+1$ gaps, an orientation for each path, and a string
with $r$ openings, $r$ closings and $d$ middle vertices. With gap sizes
fixed, the string is parsed until that gap's paths have all closed.
Invalid strings may be discarded. Thus the number $A$ of compatible
orders satisfies $$A\le (f+r)! 2^r M_{r,d},
 \qquad M_{r,d}=\frac{(2r+d)!}{r!r!d!}.$$ If at least two paths occupy
the same gap, the weak composition factor $\binom{f+r}r$ is replaced by
$\binom{f+r}r-\binom{f+1}r$, since distinct gaps correspond to choosing
$r$ of $f+1$ (the second binomial is zero if impossible).

Let $S$ be chosen uniformly from the $2^n$ subsets, independently of
both orders. The expected number of $T\ne S$ with a collision of the
given graph type is, by independence of the two orders, at most
$$\begin{aligned}
 &2^{-n}\frac{(n)_h}{f!\prod_j a_j!}\left(\frac A{h!}\right)^2
 \le 2^{-n}\binom nh\frac{R_h 4^rM_{r,d}^2}{\prod_j a_j!},\\
 &R_h=\frac{(f+r)!^2}{f!h!}\le \frac{(h-d)!}{h!}
 \le\min(1/d!, (e/h)^d).
\end{aligned}$$ The middle inequality follows by log-convexity of
factorial, and the last by the geometric mean of the largest $d$ factors
of $h!$. Summing the multiplicity types with fixed $r,d$ gives
$\sum (\prod_j a_j!)^{-1}=\binom{d+r-1}{r-1}/r!$, by ordering the $r$
nonnegative length excesses. Since this binomial is at most $2^{d+r}$
and $M_{r,d}\le3^{2r+d}$, the contribution for fixed $h,r,d$ is bounded
by $$2^{-n}\binom nh C^r C^d R_h/r!$$ for an absolute constant $C$. On
$h\ge n/4$, summing $d\ge1$ is $O(1/n)$ while summing $r$ gives at most
$e^C$. On $h<n/4$, the factorial bounds make the total bounded by a
constant times the binomial lower tail, which tends to zero. Thus
collisions with any long path occur for a random $S$ with probability
$o(1)$.

For $d=0$, the relative counting bound for a shared gap in either order
gains a factor at most $1-\binom{f+1}r/\binom{f+r}r$; apply a union
bound to the two orders. For fixed $r$ this tends uniformly to zero on
$h\ge n/4$, since $f=h-2r$. The tail of $\sum C^r/r!$ controls large $r$
and the binomial bound controls small $h$. Therefore with probability
$1-o(1)$ over both orders and $S$, *every* matching $T$ consists only of
disjoint single-edge paths in distinct fixed-point gaps in both orders.
Such a collision decomposes into individually permissible switches, with
no other member of $S$ between the endpoints in either order.

For a uniform subset of size $k$ with $k/n\to p\in(0,1)$, the same
estimates replace the factor $2^{-n}\binom nh$ by
$\binom n{k+r}/\binom nk\le C_p^r$ since $h=k+r$. In particular
$h\ge pn/2$ for large $n$; the geometric $d\ge1$ suppression and the
distinct-gap argument remain unchanged, with a larger factorial tail
constant. -2.8ex -0.8ex -.2ex 1.45ex .2exLocal switches and Poisson
counts For an unordered pair of points let $a,b$ be their positive rank
distances in the two orders. Its gadget consists of both endpoints and
all intervening points in either order; its size is between
$\max(a,b)+1$ and $a+b$. The switch is permissible exactly when one
endpoint and no other gadget point belongs to $S$. Switching to the
other endpoint preserves the whole pattern. Disjoint gadgets give
commuting independent choices of whether to switch.

Fix $L$. Let $N_{ab}$ count pairs of distances $a,b\le L$. Their joint
factorial moments converge to those of independent Poisson variables of
mean two. For $r$ designated pair types, disjoint-endpoint choices of
first-order positions number $n^r+O_{L,r}(n^{r-1})$ (choose left
endpoints), and compatible disjoint second-order values number
$2^r n^r+O_{L,r}(n^{r-1})$. The latter assignments have probability
$1/(n)_{2r}$, giving limit $2^r$. Graphs of shared endpoints with $c$
connected components and $v$ vertices have $v\ge2c+1$; bounded
prescribed offsets allow $O_{L,r}(n^c)$ position assignments and equally
many value assignments. Their contribution is $O(n^{2c-v})=o(1)$. This
proves the joint Poisson limit by factorial moments.

With probability $1-o(1)$ all close gadgets are disjoint and each has
size exactly $a+b$. Shared endpoints were just bounded. For two close
pairs whose first-order bands intersect, there are $O_L(n)$ possible
first-order choices and the second-order closeness probability is
$O_L(n^{-2})$ for disjoint endpoints. Symmetrically the same holds for
intersecting second-order bands. With bands disjoint in both orders, a
conflict requires a remaining point in a first-order band of one pair
and the second-order band of the other. Conditional on the endpoints its
probability is $O_L(1/n)$ by uniform remaining assignments. There are
$O_L(n^2)$ candidate disjoint position pairs, each with probability
$O_L(n^{-2})$ of second-order closeness. Similarly for one pair, a
doubly counted blocker needs a remaining interior position to have an
interior value, with conditional probability $O_L(1/n)$. Summing these
bounds establishes both assertions.

The expected number of all endpoint pairs with fixed distances $a,b$ is
$2(n-a)(n-b)/(n(n-1))\le2$. For independent half-selected $S$,
permissibility conditional on the actual gadget has probability
$2^{1-|G|}\le2^{-\max(a,b)}$. Hence the probability of any permissible
switch with $\max(a,b)>L$ is at most $2\sum_{m>L}(2m-1)2^{-m}$. For
uniform size $k$ with $k/n\to p$, conditional on which endpoint is
selected, the probability of omitting all at least $\max(a,b)-1$
blockers is at most $(1-p/2)^{\max(a,b)-1}$ for large $n$. This again
gives a summable tail tending to zero as $L\to\infty$. -2.8ex -0.8ex
-.2ex 1.45ex .2exMultiplicity and the product limit If $m_\pi(S)$
denotes multiplicity of the pattern of a subset, then
$$X_n/2^n=\mathbb E[1/m_\pi(S)\mid\pi].$$ For fixed $L$, let $A_L(S)$
count permissible close switches. On the good events established above
and with no long permissible switch, the exact multiplicity is
$2^{A_L(S)}$. The upper bound follows from the global graph lemma and
the lower bound from disjoint commuting switches. Conditional on the
permutation, if the close gadgets are disjoint and of size $a+b$,
independent half-selection gives expectation of $2^{-A_L(S)}$ equal to
$$P_{n,L}=\prod_{a,b\le L}(1-2^{-a-b})^{N_{ab}}.$$ The other events
contribute at most their joint probabilities, since all quantities lie
in $[0,1]$. In particular $$\limsup_n\mathbb E|X_n/2^n-P_{n,L}|
 \le 2\sum_{m>L}(2m-1)2^{-m}.$$ For fixed proportional length
$k/n\to p$, on any bounded number of gadget vertices the inclusion
labels of a uniform $k$-subset tend in total variation to independent
Bernoulli($p$) labels, by their hypergeometric probabilities. The number
of these vertices is tight for fixed $L$ by the joint Poisson limit.
Permissibility probability tends to $2p(1-p)^{a+b-1}$; hence the same
approximation holds for
$P_{n,L,p}=\prod_{a,b\le L}(1-p(1-p)^{a+b-1})^{N_{ab}}$ with the
geometric $p$-tail just obtained. All these estimates apply jointly for
finitely many proportions and the total count.

For fixed $L$, the product limits follow by the Poisson convergence.
Since each of the positive sequences of weights $w_{ab}=2^{-a-b}$ or
$p(1-p)^{a+b-1}$ is summable and bounded away from one,
$\sum K_{ab}|\log(1-w_{ab})|$ has finite expectation. Thus the infinite
products exist almost surely and are strictly positive. Taking
$L\to\infty$ using the tail estimates proves the distributional
convergence, jointly. Boundedness by one gives all positive moments.
Finally independent Poisson expectations give
$\mathbb E Z^s=\exp(2\sum_{a,b}((1-2^{-a-b})^s-1))$. Using
$\sum 2^{-a-b}=1$ and $\sum2^{-2(a+b)}=1/9$ gives the stated mean and
variance, and likewise the proportional-length moments. Relative
variance is positive, so proportional-length counts do not concentrate
as an ordinary Poisson count with the same diverging mean would.

The theorem answers Fokuoh's literal root conjecture positively and
gives the exact mean and normalized law asked in 2026. It also sharply
refines the earlier known negative answer to near-perfect packing. We do
not claim any general multivariate Poisson theorem for sparse or moving
extreme lengths. -2.8ex -0.8ex -.2ex 1.45ex .2ex\*AI Usage OpenAI Dot
developed the collision encoding, exact Poisson limit and multiplicity
proof; 36 compatible-order and 20,368 multiplicity checks supplement but
do not replace the proof. -2.8ex -0.8ex -.2ex 1.45ex .2ex\*AI Reviewers
Independent mathematical and primary-source review checked the original
2018 conjecture, 2026 withdrawal, labelled path counting, factorial
moments and collision truncation.
