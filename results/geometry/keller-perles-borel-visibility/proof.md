# The question

Points $p,x$ of a set $T\subset\mathbb R^2$ see one another if the closed segment $[p,x]$ is contained in $T$. The set is *finitely starlike* if every finite subset has a common viewer in $T$. Peterson asked whether there is a uniform finite test for this property. Keller and Perles answered negatively by transfinite induction: for each $k\geq2$ their counterexample passes the $2k+3$-point test but fails the $2k+4$-point test (Keller and Perles 2020, Theorem 1.4). They then asked:

> Can a topological restriction, such as Borel measurability, be imposed on the counterexamples in Theorem 1.4? (Paraphrase.) *Keller and Perles, §4, p. 10 (2020 preprint)*



**Theorem 1**. *For every $k\geq2$ there is a set $T\subset\mathbb R^2$ that is both $F_\sigma$ and $G_\delta$, such that every subset of at most $2k+3$ points has a common viewer in $T$, whereas some $2k+4$ points have none.*



# A compact set on the dividing line

Let $A\subset[0,1]$ be binary fractal percolation, conditioned on nonextinction. At each step retain each of the two dyadic children of each retained interval independently with probability $2^{s-1}$, where $$1-\frac2k < s < 1-\frac2{k+1}.$$ The limit is compact and almost surely has Hausdorff and upper box dimension $s>0$. It contains no dyadic rational almost surely: a fixed dyadic rational belongs to at most two nested cell paths, and the probability that either path is retained for $n$ levels tends to zero. By Shmerkin and Suomala’s Corollary 5.14 (Shmerkin and Suomala 2020), $A$ almost surely contains no nontrivial $(k+1)$-term arithmetic progression.

We use two further results of Shmerkin and Suomala. Their Corollary 6.8 and its proof give the following local intersection statement for $k\geq3$. Suppose a system of $k-2$ polynomials has a regular zero in $(0,1)^k$ with distinct coordinates, and its two-dimensional tangent space projects isomorphically to every pair of coordinates. Inside any sufficiently small product of intervals around that zero, with positive probability $A^k$ meets the zero sets of *all* sufficiently nearby polynomial systems of the same degree bound. Indeed their proof localizes to disjoint dyadic intervals about the given coordinates. The transversality hypotheses of that corollary are satisfied: fixing one coordinate cuts the tangent dimension to one, and fixing at least two cuts it to zero. Its dimension requirement is $s>(k-2)/k$, as chosen above. For $k=2$ there are no equations: two prescribed disjoint intervals both meet $A$ with positive probability if they have nonempty interior in $[0,1]$.

Their Lemma 3.1 gives recurrence of any measurable event of positive probability: in every sufficiently deep generation of the surviving tree some interval has renormalized descendants with that event. By self-similarity the same is true within each surviving dyadic interval.

We make the recurrence simultaneous in a countable form. Let $B\subset(0,1)^k$ range over closed rational boxes with pairwise disjoint coordinate intervals, and let $D$ range over closed rational boxes in the finite-dimensional coefficient space of $(k-2)$-tuples of polynomials of degree at most two. The event $$E_{D,B}:\qquad
   \text{every \(P\in D\) has a zero in \(A^k\cap B\)}$$ is measurable. In fact it is closed in the space of nonempty compact subsets of $[0,1]$ with the Hausdorff metric: for each fixed $P$ take a converging subsequence of zeros in the compact box $B$. For $k=2$ use the singleton coefficient space with no equations. Fix a realization of $A$ with all the properties above, including recurrence of every positive-probability $E_{D,B}$ within every surviving dyadic interval. The list of events and intervals is countable.

# Every $k$ lower points have an upper viewer

Keller and Perles call a subset of the horizontal axis a *$k$-shutter* if every $k$ points in the lower half-plane can be seen from above through it, but some $k+1$ lower points cannot. Seeing through $A$ means that all axis crossings of the sight lines lie in $A$. We show that the fixed compact set from the preceding section is such a shutter.

Let $(x_i,-h_i)$, $1\leq i\leq k$, be arbitrary distinct lower points, with $h_i>0$. Choose $c_0\in A$ so that $$b_i^0=(x_i-c_0)/h_i$$ are pairwise distinct. An equality excludes at most one value of $c_0$ per pair (and none for distinct sites of equal height), while $A$ is uncountable. For a dyadic interval $[c,c+\ell]$, a possible viewer is $(c+\ell u,\ell v)$ with $v>0$. Its line to site $i$ crosses the axis at $c+\ell z_i$, where a direct interpolation yields $$z_i=\frac{u+b_i v}{1+\ell v/h_i},
 \qquad b_i=\frac{x_i-c}{h_i}.
 \tag{1}$$ At $c=c_0,\ \ell=0$ this is the plane $z=u\mathbf1+v b^0$. Choose $u$ near $1/2$ and a small $v>0$ so that its point $z^*$ has distinct coordinates inside $(0,1)$. Every pair of coordinate functionals on the plane is independent, since the $b_i^0$ are distinct.

Write $L_i(z)=b_i-b_1-\ell(z_i/h_i-z_1/h_1)$. Eliminating $u,v$ from (1) gives the polynomial system $$P_i(z)=(z_i-z_1)L_2(z)-(z_2-z_1)L_i(z)=0,
                 \qquad 3\leq i\leq k.                 \tag{2}$$ At $(c,\ell)=(c_0,0)$, (2) defines the plane above and has rank $k-2$: its derivative in coordinates $3,\ldots,k$ is diagonal with nonzero entry $b_2^0-b_1^0$. Choose a small closed rational box $B$ around $z^*$, with disjoint coordinate intervals. On this box and for parameters close enough to $(c_0,0)$, one has $L_2(z)\ne0$ and $$v=\frac{z_2-z_1}{L_2(z)}>0.$$ Every zero of (2) in $B$ then recovers (1) by taking $u=z_1(1+\ell v/h_1)-b_1v$. The same recovery works when $k=2$, with no equations in (2).

The localized intersection result gives a rational coefficient box $D$ around the limiting system for which $E_{D,B}$ has positive probability. In detail, choose $B$ sufficiently small first; choose $D$ inside the open neighborhood given by the result, with the limiting system in its interior. By coefficient continuity, the system (2) belongs to $D$ whenever $c$ is sufficiently close to $c_0$ and $\ell$ is sufficiently small. Take a dyadic interval on the surviving branch at $c_0$ wholly within this allowed neighborhood. Recurrence inside it gives an arbitrarily fine interval $[c,c+\ell]$ whose rescaled descendants satisfy $E_{D,B}$. Thus the actual system (2) has a zero in $B$ with all $c+\ell z_i\in A$. Recovery from (1) gives the desired viewer. The argument applies to each tuple on the *same* realization; only the rational events and dyadic intervals had to be chosen simultaneously.

No upper viewer can see all points $(i,-1)$, $0\leq i\leq k$, through $A$: their crossings would form a positive-step $(k+1)$-term arithmetic progression. Thus $A$ is a $k$-shutter.

# The planar counterexample

Let $T$ consist of both open half-planes and $A$ on their common line. The complement is that closed line intersected with the open complement of the compact copy of $A$, so both $T$ and its complement are $F_\sigma$ and $G_\delta$.

For a collection of at most $2k+3$ points, if there are no axis points then any point of $A$ sees all, and if there is just one axis point it sees all. If there are at least two axis points, one open half-plane contains at most $k$ of the remaining points. Reflecting the shutter argument if needed, choose a viewer in the opposite half-plane who sees these at most $k$ points. It also sees the same-side points and all axis points. For a family of fewer than $k$ points in the first half-plane, pad it with distinct sites there.

For failure take the $k+1$ points $(i,-1)$, $0\leq i\leq k$, their reflections above the line, and two distinct points of $A$. An upper viewer cannot see the lower family and conversely. An axis viewer cannot see both axis points, since the whole interval between them would then be in $A$. The arithmetic progression obstruction rules this out. This proves the theorem.

# Sharp infimum for the shutter dimension

For compact $k$-shutters the infimum of packing dimension is $1-2/k$. Indeed, test any $k$-point abscissa pattern on the horizontal line at height $-1$. Its crossings from a common upper viewer give a positive homothet of that pattern in the shutter. In particular the shutter contains homothets of an open family of patterns, so Shmerkin and Suomala’s Proposition 5.12(1) (Shmerkin and Suomala 2020) gives packing dimension at least $1-2/k$. Conversely, percolation in our range of parameters has equal Hausdorff and upper box dimensions $s$, hence packing dimension $s$. We can choose $s$ arbitrarily close above the bound. No endpoint attainment is asserted.

# Scope and related work

The shutter reduction and the unrestricted counterexample are due to Keller and Perles (Keller and Perles 2020, 2023). The addition is a compact shutter realizing their exact sizes with a Borel planar set. The fractal percolation result supplies local intersections, and the change of scale in (1) makes these intersections available for all lower configurations. The construction is probabilistic; it does not assert a deterministic procedure for making a shutter.

# AI Usage

OpenAI Dot developed the dyadic zoom and polynomial elimination and combined them with the published random-fractal intersection theorems. The proof uses no numerical tests or computed witness.

# AI Reviewers

An independent OpenAI reviewer checked the source question, the localized intersection theorem and its transversality hypotheses, the elimination and positive viewing height, the countable recurrence argument, the exact visibility and Borel conclusions, and the sharp packing-dimension infimum.





Keller, Chaya, and Micha A. Perles. 2020. “No Krasnoselskii Number for General Sets in $\mathbb{R}^2$.” arXiv:2012.06014. <https://arxiv.org/pdf/2012.06014#page=10>.





———. 2023. “No Krasnosel’skiı̆ Number for General Sets.” *Israel Journal of Mathematics* 256 (1): 345–61. <https://doi.org/10.1007/s11856-023-2501-0>.





Shmerkin, Pablo, and Ville Suomala. 2020. “Patterns in Random Fractals.” *American Journal of Mathematics* 142 (3): 683–749. <https://doi.org/10.1353/ajm.2020.0024>.




