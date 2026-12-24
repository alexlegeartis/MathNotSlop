# The questions and a deletion test

Bordalo, Caspard and Monjardet [@bcm2009 Section 6, pp. 268--269] ask
for the posets $P$ with $|\mathcal G_P|=2$, for the posets $P$ with
$\mathcal G_P$ a lattice, and whether the minimal elements of
$\mathcal G_P$ must have equal cardinality. As in their fixed-poset
model, write $\downarrow x,\uparrow x$ for the principal ideal and
filter, and $\mathcal O(P)$ for all ideals. A geometry in $\mathcal G_P$
is an intersection-closed subfamily of $\mathcal O(P)$ containing
$\varnothing,P$ and all $\downarrow x$, and accessible upwards: each
proper member $S$ has a member $S+x$ obtained by adding one point. These
conditions give singleton closure $\downarrow x$.

Write $a(S)=|\{x\notin S:S+x\in\mathcal G\}|$. All covers of closed sets
add one point: extend the lower endpoint to $P$ by accessibility,
intersect each set on the chain with the upper endpoint, and remove
repeats. A nonempty nonprincipal closed set $S$ is removable by itself
precisely when $a(S)=1$ and none of its one-point closed deletions $L$
has $a(L)=1$. Indeed, the first condition is exactly meet-irreducibility
in the closure lattice (the top itself cannot be removed), and
accessibility can fail only at such an $L$. By the cover theorem of
[@bcm2009 Theorem 5.1], all lower covers in $\mathcal G_P$ are single
deletions. In particular a geometry with no valid single deletion is
minimal.

# Exactly two

For $x\in P$ put $I_x=P\setminus\uparrow x$ and $M_x=\max I_x$. Call $x$
admissible if $|M_x|\ge 2$ and every member of $M_x$ is incomparable to
$x$. Then $|\mathcal G_P|=2$ if and only if there is a unique admissible
$x$, and, writing $I=I_x$ and $M=M_x$, both tests hold:

1.  For every $r\in M$, either $|\max(I\setminus\{r\})|\le1$ or
    $\max(I\setminus\{r\})$ contains a point strictly below both $r$ and
    $x$.

2.  If $x$ has exactly one upper cover $y$, then some $r\in M$ satisfies
    $r<y$.

The two geometries are $\mathcal O(P)$ and
$\mathcal O(P)\setminus\{I\}$. All tests are polynomial time in the
order matrix, without enumerating the ideals.

In $\mathcal O(P)$ the meet-irreducibles are exactly the $I_x$, with
sole addable point $x$. The predecessor $I_x-r$, for $r\in M_x$, can add
$r$ and can also add $x$ exactly when $r\nless x$. Thus the top
deletions are precisely the admissible $x$; this is the coatom criterion
of [@bcm2009 Proposition 8] in these terms. With exactly one such $x$,
let $\mathcal H=\mathcal O(P)\setminus\{I\}$.

The newly meet-irreducible members of $\mathcal H$ are $K=I-r$,
$r\in M$: they lose the addition $r$ and retain $x$. For $s\in\max K$,
the possible additions to $I-\{r,s\}$ are $s$, always, $r$ iff
$s\nless r$, and $x$ iff $s\nless x$; this count is unchanged by
removing $I$. Hence no $K$ is deletable exactly under test 1. An old
meet-irreducible can become deletable only by losing $I$ as an
obstructing predecessor; the sole possible one is $U=I+x$. This $U$ is
meet-irreducible exactly when $x$ has the sole upper cover $y$, in which
case $U=I_y$ and $\max U=M\cup\{x\}$. Each retained predecessor $U-r$,
$r\in M$, can add $r$ and can add $y$ iff $r\nless y$. This gives test 2
and accounts for every possible further deletion.

# When there is a lattice

Call $\varnothing$ compulsory. A nonempty ideal $A$ is compulsory if for
every $z\notin A$ there is an $x\notin\uparrow z$ such that
$$A\subseteq\downarrow z\cup\downarrow x.$$ Then $\mathcal G_P$ is a
lattice if and only if every proper compulsory ideal has a one-point
compulsory enlargement. In that case the compulsory ideals form the
least geometry. The criterion is intrinsic and does not enumerate
geometries, although its quantification over ideals is not claimed
polynomial time.

To prove this, fix a nonempty ideal $A$ and $z\notin A$. Some geometry
has $z\in\operatorname{cl}(A)$ if and only if for each
$x\notin\uparrow z$ some member $y$ of $A$ incomparable with $z$ lies
outside $\downarrow x$. For necessity, if this test fails at $x$, take a
saturated closed chain through $\downarrow x$ in any geometry. The
corresponding linear extension lists every such incomparable $y$ before
$z$, and it also lists every member of $A$ comparable with $z$ before
$z$, since such a member is below $z$. The prefix immediately before $z$
is closed and contains $A$.

For sufficiency, choose for every $x$ a linear extension through
$\downarrow x$ in which $z$ precedes some $y\in A$ incomparable with
$z$. For $x\notin\uparrow z$ the test puts $z,y$ both in the
complementary block, where they can be ordered as needed. For
$x\in\uparrow z$, choose an incomparable $y\in A$, which exists by the
test applied to any point of $A$. Either $y$ is outside $\downarrow x$,
or both can be ordered inside it. Take the intersection closure of all
prefixes of the chosen orders. It contains the principal ideals and
consists entirely of ideals. Its closure of a set is the intersection of
its shortest containing prefixes. If $u,v$ are distinct outside a closed
$S$ and $u\in\operatorname{cl}(S+v)$, an order in which $u$ follows
every point of $S$ must list $v$ after $u$. Hence
$v\notin\operatorname{cl}(S+u)$. This anti-exchange property gives
accessibility: choose an inclusion-minimal nonempty
$\operatorname{cl}(S+u)\setminus S$; any second point in it would by
anti-exchange have strictly smaller enlargement. The family is therefore
a geometry, and every chosen containing prefix for $A$ contains $z$.

Negating this closure test for all $z\notin A$ shows that the compulsory
ideals are exactly the intersection of all geometries. They already
satisfy every defining condition except possibly accessibility. The
family $\mathcal G_P$ is a finite join-semilattice by [@bcm2009]; such a
family is a lattice exactly when it has a least element. Any least
element must be this intersection, which proves the criterion.

# Minimal geometries of unequal sizes

Take the poset on $0,\ldots,5$ with the strict comparisons
$1<3,\ 2<3,\ 0<4,\ 1<4,\ 0<5$. Encoding ideals as $\sum_{i\in I}2^i$,
the ideals are
$$0,1,2,3,4,5,6,7,14,15,19,23,31,33,35,37,39,47,51,55,63,$$ and the
principal ideals are $1,2,4,14,19,33$. Here are two sequences of valid
deletions. Each entry gives the deleted ideal, its sole addable point,
and every closed predecessor with its number of addable points, in the
current family: $$\begin{array}{c|l}
17 &(37,1;5:2,33:2),\ (5,1;1:3,4:2),\\[-2pt]
   &(51,2;19:2,35:2),\ (55,3;23:2,39:2)\\
18 &(51,2;19:2,35:2),\ (35,2;3:3,33:2),\ (55,3;23:2,39:2).
\end{array}$$ In the two resulting families, the full lists of
nonprincipal meet-irreducibles $S$ and a blocking predecessor $L$ with
$a(L)=1$ are $$\begin{array}{c|l}
17 &(23,19),(31,23),(35,33),(39,35),(47,39)\\
18 &(23,19),(31,23),(37,33),(39,37),(47,39).
\end{array}$$ All entries follow by testing the indicated masks after
adding absent bits. Thus neither family admits a deletion, and their
sizes differ.

For an ordinal sum $P_1\oplus P_2$, a full closed chain must pass
through $P_1$, so this ideal belongs to every geometry. Each geometry
splits into its lower family on $P_1$ and its upper family after
removing $P_1$, on $P_2$. Conversely any two such families glue: cross
intersections return the lower set, and accessibility holds on either
side of $P_1$. Hence the semilattice is their product and cardinalities
add with one shared closed set. With $k$ copies of the six-point example
the two minimal cardinalities are $16k+1$ and $17k+1$.

# Related work {#related-work .unnumbered}

The source already characterizes a unique coatom and uses single
deletions to enumerate geometries. We use that deletion theorem; the
tests above concern exactly two geometries and the existence of a least
one, rather than a new unique-coatom characterization. The lattice proof
uses the classical representation by linear orders, with choices subject
to a given principal ideal and a prescribed relative order.
