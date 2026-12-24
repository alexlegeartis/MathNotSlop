# The question

An individual cutset for a point $x$ of a finite poset $P$ is a set
$S_x$ of points incomparable to $x$ such that $S_x\cup\{x\}$ meets every
maximal chain. The cutset number is the smallest $m$ for which every
point has such a set of size at most $m$. Height is the maximum number
of points in a chain; width is the maximum cardinality of an antichain.
Write $w(m,h)$ for the maximum width at cutset number $m$ and height
$h$.

Kézdy, Markert, and West (Kézdy, Markert, and West 1990, 116) found
sharp orders with one parameter fixed. They described a factorial upper
bound and exponential constructions on the diagonal and asked whether
$\log w(m,m)=O(m)$. The upper bound below settles this question. It does
not determine the exact maximum or resolve their separate
small-parameter conjectures.

# The set-pair bound

Let $A$ be an antichain of $P$. For each $x\in A$, choose a maximal
chain $C_x$ containing $x$ and an individual cutset $S_x$ of size at
most $m$. Each $C_x$ is disjoint from $S_x$. For $x\ne y$, $C_y$ does
not contain $x$, and therefore $C_y\cap S_x\ne\varnothing$. This is a
Bollobás set-pair system (Bollobás 1965).

For clarity, take a uniform random permutation of $P$. The event that
all of $C_x$ appears before all of $S_x$ has probability
$\binom{|C_x|+|S_x|}{|C_x|}^{-1}$. The events for distinct $x,y$ are
disjoint: a point in $C_x\cap S_y$ would have to be both before and
after a point in $C_y\cap S_x$. Summing and using the bounds on $m,h$
gives $$\sum_{x\in A}\binom{|C_x|+|S_x|}{|C_x|}^{-1}\le 1,
  \qquad
  |A|\le\binom{m+h}{h}.$$ The original binary forest construction
(Kézdy, Markert, and West 1990, Theorem 2.4) gives $w(m,m)\ge 2^m$.
Namely, take two disjoint complete binary rooted trees with $m$ levels,
ordered by ancestry. A point’s cutset consists of the other root and the
siblings along the path to that point. For a leaf the $m$ different
branches off this path, including the other tree, each require a cut
point: choose a maximal chain into each branch and note that any
eligible point on it lies off the path. The cutset number is $m$, and
the leaves give width $2^m$. Hence $\log w(m,m)=\Theta(m)$.

# Existence of the diagonal rate

We may use bounded rather than exact parameters in defining $w$. Indeed,
adding an ordinal-sum chain above the whole poset increases its height
without changing its cutset number. Adding $k$ isolated points increases
its cutset number $c$ to $c+k$: old points must include all isolates,
while a new isolate can use the other $k-1$ isolates and a set of at
most $c+1$ old points meeting every old maximal chain. Such a set comes
from any old point and its individual cutset. Neither operation lowers
the width.

Given posets $P,Q$, add a least point to $Q$, forming $Q^+$. At each
element of a maximum antichain $A$ of $P$, substitute a copy of $Q^+$,
with other elements left as singletons. Between fibers use the order
between their labels in $P$. A maximal chain projects to a maximal chain
of $P$ and uses a maximal chain in each fiber that it meets. It meets at
most one enlarged fiber, so its length is at most $h(P)+h(Q)$.

For a point over label $p$, lift an individual cutset for $p$ using the
least point in each enlarged fiber or the point in a singleton. The
lifted points are incomparable to the chosen point and hit all maximal
chains whose projections avoid $p$. The remaining chains are handled by
an individual cutset inside its own fiber. Thus the new cutset number is
at most the sum of the two old cutset numbers. The copies over $A$ are
mutually incomparable and have width $w(Q)$, where here $w(Q)$ denotes
the width of $Q$. Taking optimal posets gives
$$w(m_1+m_2,h_1+h_2)\ \ge\ w(m_1,h_1)\,w(m_2,h_2).$$ Fekete’s lemma now
gives $$\gamma=\lim_{m\to\infty}m^{-1}\log w(m,m)
       =\sup_{m\ge 1} m^{-1}\log w(m,m).$$ In particular
$\log 2\le\gamma\le\log4$.

The original fringe-and-webbing construction slightly improves the lower
endpoint. Its parameters $l=c=1$ in Construction 2.1 and Lemma 2.2 of
(Kézdy, Markert, and West 1990) give $$w(m,h)\ge p\,w(m-p+1,h-2)
                +\lfloor p^2/4\rfloor\,w(m-p,h-2)
 \quad (h\ge 3,\ 2\le p\le m).$$ The $p$ fringe copies and the
$\lfloor p^2/4\rfloor$ web copies contribute mutually incomparable
antichains. At $(m,h,p)=(4,3,3)$ this gives
$w(4,3)\ge 3\cdot3+2\cdot2=13$. At $(5,5,2)$ it gives
$w(5,5)\ge 2\cdot13+8=34$, yielding $\gamma\ge\log(34)/5$. The
construction is from (Kézdy, Markert, and West 1990); the use of
supermultiplicativity turns this finite example into a bound on the
limiting rate.

# AI Usage

OpenAI Dot identified the chain–cutset set pairs and developed the
antichain-substitution argument for the rate.

# AI Reviewers

A separate OpenAI Dot review checked the exact source statement,
cross-intersections, forest lower bound, exact-parameter padding,
maximal-chain projection, and supermultiplicativity argument.

## References

Bollobás, Béla. 1965. “On Generalized Graphs.” *Acta Mathematica
Academiae Scientiarum Hungaricae* 16: 447–52.
<https://doi.org/10.1007/BF01904851>.



Kézdy, André E., Matthew Markert, and Douglas B. West. 1990. “Wide
Posets with Fixed Height and Cutset Number.” *Order* 7 (2): 115–32.
<https://doi.org/10.1007/BF00383761>.


