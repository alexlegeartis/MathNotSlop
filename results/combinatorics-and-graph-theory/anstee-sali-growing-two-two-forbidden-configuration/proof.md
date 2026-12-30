# The question

In their September 2014 manuscript (Anstee and Sali 2014, Problem 3.12, p. 8), subsequently published in 2016 (doi:10.1556/012.2016.53.2.1335), Anstee and Sali ask for the
order of $\operatorname{forb}(m,m^\alpha\cdot F_3)$, where $F_3$ has
columns $(1,1,0,0)^\top$ and $(0,0,1,1)^\top$. Here
$\operatorname{forb}(m,t\cdot F_3)$ is the largest number of distinct
columns in a binary $m$-rowed matrix containing no copy, under row and
column permutations, of $t$ repetitions of each column. Multiplicity
$m^\alpha$ is rounded down. The author presentation (Anstee 2014) states
the order $\Theta(m^{2+\alpha})$ as a conjecture. The fixed-$t$ bound of
(Anstee and Lu 2013), when tracking $t$, gives order at most
$\min\{t^2m^2,tm^3\}$ (Anstee and Sali 2014).

<div class="theorem">

**Theorem 1**. *For integers $m\ge0$ and $t\ge2$,
$$\operatorname{forb}(m,t\cdot F_3)\le t-1+\frac92 t m(m+1).$$ For each
fixed $\alpha>0$,
$\operatorname{forb}(m,\lfloor m^\alpha\rfloor\cdot F_3)=\Theta_\alpha(m^{2+\alpha})$.*

</div>

# A weighted carry

Allow multisets of columns, with individual multiplicity at most $t-1$.
Let $A$ be such a multiset avoiding $t\cdot F_3$. Delete one coordinate,
and let $a_0(c),a_1(c)$ be the multiplicities of projected type $c$ from
the two sides. Following the setup of (Anstee and Lu 2013), separate the
projected copies into a primary multiset $P$ and a carry $C$. If
$a_0+a_1<t$, put all copies in $P$. Otherwise put $\max(a_0,a_1)$ copies
in $P$ and $\min(a_0,a_1)$ in $C$. Thus $|A|=|P|+|C|$. Both multisets
have individual multiplicities at most $t-1$. Also $P$ avoids
$t\cdot F_3$, since its selected copies can lift to distinct original
copies.

The support of $C$ avoids $F_3$: two carry types exhibiting opposite
$2+2$ traces would each lift to at least $t$ copies of their trace on
the same four surviving rows. Crucially the *weighted* multiset $C$
avoids $t\cdot G$, with $G=(100\mid011)$. Each carry type has at least
its carry multiplicity on each side of the deleted coordinate. Thus a
copy of $t\cdot G$ would lift its $100$ traces with a new $1$ and its
$011$ traces with a new $0$, yielding $t\cdot F_3$ in $A$. The two
classes have different traces, so these lifts do not reuse copies.

# The carry bound

Suppose $C$ has $d$ rows. Within one cardinality level any two distinct
support members differ by exactly one element on each side, since the
support avoids $F_3$. Such a level is a sunflower with a common center
and one-element petals, or the complement of such a sunflower. Indeed,
choose two sets $R+a,R+b$. Any further set differing by one exchange
from both contains $R$ or is $(R\setminus\{r\})\cup\{a,b\}$. A further
set $R+c$ with $c\notin\{a,b\}$ cannot coexist with the latter type. The center-nesting and petal argument below is a weighted version of Anstee and Lu’s proof of Lemma 2.1 (Anstee and Lu 2013); retaining carry multiplicities removes an extra factor of $t$ in their unweighted support bound.

The levels of mass below $3t$ contribute at most $3t(d+1)$. Assign each
other level to a single sunflower or inverse sunflower type. In the
sunflower levels the centers $B_i$, of size $i-1$ at level $i$, are
nested. Otherwise for some $i<j$ take $p\in B_i\setminus B_j$ and
distinct $r,s\in B_j\setminus B_i$. All columns in level $i$ except
petals $r,s$ have trace $100$ on $(p,r,s)$, losing at most $2(t-1)$
copies. All columns in level $j$ except petal $p$ have trace $011$,
losing at most $t-1$. Both remaining masses are at least $t$, a
contradiction.

Fix a point $p$ and consider its petal weights in increasing order of
the corresponding sunflower levels. Their sum is below $3t$. Otherwise
take the shortest prefix of weight at least $t$. Its weight is at most
$2t-2$, leaving at least two later levels, since a single petal weight
is at most $t-1$. Choose distinct $r,s$ in the last such center and
outside the final center of the prefix, using strict nesting and the two
later ranks. All prefix petal-$p$ copies have trace $100$ on $(p,r,s)$,
giving at least $t$ copies. At the last level, the columns other than
petal $p$ give at least $3t-(t-1)$ copies of $011$, again a
contradiction.

Thus heavy sunflower levels contribute at most $3td$. Complementing
entries exchanges the two columns of $G$, so heavy inverse sunflower
levels also contribute at most $3td$. We obtain $|C|\le9t(d+1)$. At
$d=m-1$ this gives an increment at most $9tm$. At $m=0$ the sole type
has multiplicity at most $t-1$. Summing proves the upper bound.

# Matching lower bound

The original packing lower bound (Anstee and Sali 2014, Theorem 1.7)
gives the required order. For a direct version, fix
$k=2+\lceil\alpha\rceil$ and $c\ge4(k-2)!$, and select each $k$-set
independently with probability $t/[c\binom{m-2}{k-2}]$, valid for all
sufficiently large $m$. Each pair has expected degree $t/c$, and its
probability of degree at least $t$ is at most $(e/c)^t$. Since
$t=\lfloor m^\alpha\rfloor$, with high probability no pair reaches $t$.
The number of selected sets is with high probability at least half its
mean $t\binom{m}{2}/[c\binom{k}{2}]$. Such a family avoids $t\cdot F_3$,
since an occurrence gives a pair contained in at least $t$ sets.

#### Scope.

The new conclusion is the uniform upper dependence and thus the sharp
order in Problem 3.12, not an exact leading constant or a result about
other repeated configurations. The case $t=1$ is the earlier
one-way-differences problem (Frankl, Füredi, and Pach 1987).

# AI Usage

OpenAI Dot located the original problem, developed the weighted carry
and petal argument, checked the scope, and prepared the note.

# AI Reviewers

An independent OpenAI Dot review checked the primary statement, the lift
in both carry directions, the sunflower classification and thresholds,
and the lower-bound probability estimate.

Part of SLOP: Small and Large Open Problems in Mathematics with AI at
scale.

<div id="refs" class="references csl-bib-body hanging-indent"
entry-spacing="0">

<div id="ref-anstee2014" class="csl-entry">

Anstee, Richard P. 2014. “Forbidden Configurations: A Shattered
History.” <https://personal.math.ubc.ca/~anstee/2014potlatch.pdf>.

</div>

<div id="ref-ansteelu2013" class="csl-entry">

Anstee, Richard P., and Linyuan Lu. 2013. “Repeated Columns and an Old
Chestnut.” *Electronic Journal of Combinatorics* 20 (4): P2.
<https://www.combinatorics.org/ojs/index.php/eljc/article/view/v20i4p2>.

</div>

<div id="ref-ansteesali2014" class="csl-entry">

Anstee, Richard P., and Attila Sali. 2014. “Large Forbidden
Configurations and Design Theory.”
<https://personal.math.ubc.ca/~anstee/applicationsinduction.pdf>.

</div>

<div id="ref-franklfuredipach1987" class="csl-entry">

Frankl, Peter, Zoltán Füredi, and János Pach. 1987. “Bounding One-Way
Differences.” *Graphs and Combinatorics* 3: 341–47.

</div>

</div>
