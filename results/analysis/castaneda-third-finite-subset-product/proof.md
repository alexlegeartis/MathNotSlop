# The question

Write $F_n(X)$ for the space of nonempty subsets of $X$ of cardinality at most $n$, with the Hausdorff topology. Multiplicities are forgotten. Castañeda Alvarado proved the product characterization at order two and asked: *“Is $[0,1]$ the only finite graph such that $F_3(X)$ is a product of two nondegenerate continua?”* (Castañeda Alvarado 2004, Question 3.15, p. 66). A later embedding theorem (Corona-Vázquez et al. 2018, Theorem 3.6) determines when $X^3$ embeds into $F_3(X)$; here neither prospective factor is prescribed. Castañeda and Illanes (Castañeda and Illanes 2006, Lemmas 5.3–5.5) previously distinguished branch singletons by local chamber counts when reconstructing a graph from its finite subset space. Our invariant is instead the Euler characteristic of local homology, which factors even for arbitrary metric continuum factors.



**Theorem 1**. *Fix $n\ge2$. For a nondegenerate connected finite graph $X$, the following are equivalent:*

1.  *$F_n(X)$ is homeomorphic to a product of two nondegenerate metric continua;*

2.  *$X$ is homeomorphic to $[0,1]$.*



The original question concerns $n=3$. We give the proof for this order first and then establish the extension to $n\ge4$. For arcs the product decomposition at every order is due to Schori (see (Andersen, Marjanović, and Schori 1993, 7–8)).

# Order three: local Euler characteristic at a branch

Use rational homology and write $$\mathrm{H}^{\mathrm{loc}}_*(P,z)=H_*(P,P\setminus\{z\};\mathbb Q),\qquad
  e_P(z)=\bigl|\chi(\mathrm{H}^{\mathrm{loc}}_*(P,z))\bigr|.$$ For a small conical neighborhood with compact link $L$, its signed local Euler characteristic is $1-\chi(L)$, also the compactly supported Euler characteristic $\chi_c$ of the open cone. The conical neighborhoods used here are explicit. Around each point of a configuration $z$, take a small closed star of radius one, with all these stars disjoint. The sets meeting every star and contained in their union form the cone on the sets reaching at least one outer tip: the cone parameter is the maximal radius, and radial rescaling recovers the base configuration. Deleting the base gives an open neighborhood of $z$. The configuration spaces here are finite polyhedra, as seen by ordering points along each edge and identifying faces when points meet.

Suppose that one star has $r$ arms. For its open version the generating series of compactly supported Euler characteristics of unordered configurations of distinct points is $(1+t)^{1-r}$. Indeed, the central vertex contributes $1+t$, and $j$ ordered-in-position points on an open edge form an open $j$-simplex of Euler characteristic $(-1)^j$. Subtract $1$ to require at least one point in a star, multiply the series for the stars in $z$, and sum degrees through three. Additivity over these open cells gives the signed local Euler characteristic.

Fix a vertex $v$ of valence $r\ge3$, and set $a=r-1$. In a small neighborhood of $\{v\}$ all points of the graph other than $v$ have valence two. The calculation gives $$\begin{array}{c|c}
\text{configuration }z & e_{F_3(X)}(z)\\\hline
 v\notin z &1\\
 \{v,p,q\},\ |\{v,p,q\}|=3 & a\\
 \{v,p\},\quad p\ne v & c=a(a+1)/2\\
 \{v\} & d=a(a^2+5)/6 .
\end{array}$$ For example, the signed value in the last row is $-a+\binom{a+1}{2}-\binom{a+2}{3}$. Thus $1<a<c<a^2$, $d\ge c$, and $d\ne ac$: equality in the last comparison would give $(a-1)(2a+5)=0$. In particular the locus $S=\{z:e_{F_3(X)}(z)\ge c\}$ in this neighborhood is an open $r$-star, parametrized homeomorphically by $p\mapsto\{v,p\}$.

# Why this star precludes a product

Assume that $F_3(X)=A\times B$ up to homeomorphism. Inside the preceding neighborhood choose an open product rectangle $U\times V$ around $\{v\}=(x_0,y_0)$. Its factors may be taken path connected: the projections exhibit $A,B$ as retracts of a finite polyhedron, hence as metric absolute neighborhood retracts. Neither continuum has isolated points.

Relative Künneth over $\mathbb Q$ gives $$\mathrm{H}^{\mathrm{loc}}_*(A\times B,(x,y))\cong\mathrm{H}^{\mathrm{loc}}_*(A,x)\otimes\mathrm{H}^{\mathrm{loc}}_*(B,y)$$ as graded vector spaces (the two coordinate complements form an excisive open cover of the point complement). The rectangle contains a configuration $(x_*,y_*)$ of three distinct ordinary points. This is a Euclidean point, so each of its two local homology factors has total dimension one. Pairing each $x$ with $y_*$ and each $y$ with $x_*$ therefore gives finite total dimension everywhere in both factors; no triangulation of either factor is assumed. Consequently $e(x,y)=\alpha(x)\beta(y)$, where $\alpha=e_A$, $\beta=e_B$, and $\alpha(x_*)=\beta(y_*)=1$. The table shows each factor value is either one or at least $a$.

Suppose that both $\alpha$ and $\beta$ take a value greater than one. Any pair of such values has product at least $a^2$; the only possible location is $(x_0,y_0)$. Thus the factors are one except at $x_0$ and $y_0$, respectively. Both $a$ and $c$ occur off the center in every rectangle around it. The two exceptional factor values must therefore be $a$ and $c$, but then $d=ac$, a contradiction.

It remains to consider, after exchanging factors, $\alpha\equiv1$ on $U$. In the rectangle $S=U\times D$, where $D=\{y\in V:\beta(y)\ge c\}$ contains $y_0$. We claim $y_0$ is isolated in $D$. Take a nondegenerate compact arc $J\subset U$. If distinct $y_i\in D$ tend to $y_0$, the disjoint arcs $J\times\{y_i\}$ lie in the same finite-length star. Their endpoints tend to the two distinct endpoints of $J\times\{y_0\}$, so their lengths in the star metric are uniformly bounded below. This is impossible in a finite-length star. Shrinking $V$ now gives $S=U\times\{y_0\}$ in the rectangle. As a germ at $x_0$, $U$ is consequently an $r$-star; hence $\alpha(x_0)=|1-r|=a>1$, the final contradiction.

A connected nondegenerate finite graph with no branch vertex is an arc or a circle. Borsuk and Ulam proved $F_3([0,1])\cong[0,1]^3$ (Borsuk and Ulam 1931, Theorem 6); Bott proved $F_3(S^1)\cong S^3$ (Bott 1952). A proper slice of a hypothetical product $S^3=A\times B$ misses a point, so its inclusion contracts in the punctured sphere. Projecting each such contraction onto the corresponding factor contracts both $A$ and $B$, which cannot have product $S^3$. This proves the case $n=3$.

# Higher orders

The same radial cone and cell count work with capacity $n$ instead of three. For $k$ distinct ordinary points the absolute local Euler value is $$b_{k,n}=[t^{\,n-k}]\frac{1}{(1-t)^{k-1}(1-t^2)}.$$ Indeed, changing $t$ to $-t$ in the cell count and taking the partial sum with its overall sign $(-1)^n$ gives $[t^n](t/(1-t))^k/(1+t)$. If one of the $k$ points has valence $a+1$, its factor becomes $(1-t)^{-a}-1$. Increasing $a$ by one adds $$[t^{\,n-k}]\frac{1}{(1-t)^{a+k-1}(1-t^2)}>0.$$ In particular these sign-adjusted values are nonnegative and equal the absolute values, including at a branch.

As above, in a product $P=A\times B$ the local Euler value factors as $\alpha\beta$. The finite-dimensionality argument uses one configuration of $n$ ordinary distinct points as anchor and hence works globally. Let $A_1=\{\alpha=1\}$, $B_1=\{\beta=1\}$. Configurations of $n$ distinct ordinary points form an open dense set. Thus every product rectangle contains a smaller open rectangle on which $\alpha\beta=1$. Both $A_1$ and $B_1$ have dense interiors. In particular any factor neighborhood contains a nondegenerate compact arc in the interior of its unit locus.

#### Even $n\ge4$.

We have $b_{1,n}=0$ and $b_{k,n}>0$ for $2\le k\le n$. In a product rectangle around a branch singleton $(x_0,y_0)$ the zero locus is therefore exactly the punctured $r$-star of ordinary singletons. Both center factor values are positive, but a sequence of zeros tends to the center. In at least one coordinate there must be distinct zeros tending to its center; say $\alpha(x_i)=0$ and $x_i\to x_0$. Holding a compact arc $J$ in the other factor fixed gives disjoint arcs $\{x_i\}\times J$ in this punctured star. The limits of their endpoints are distinct and in the closure of the star. The finite-length argument above rules this out.

#### Odd $n\ge5$.

Here $b_{1,n}=b_{n,n}=1$, while $b_{k,n}>1$ for $2\le k<n$: for $k=2$ the coefficient is $(n-1)/2$, and for $3\le k<n$ the coefficient of $(1-t)^{-(k-1)}$ alone is at least $k-1$. At a branch singleton the value is strictly greater than $a=r-1$: the alternating sum starts with $a$ and each subsequent pair of terms adds $\binom{a+2i}{2i+1}-\binom{a+2i-1}{2i}>0$ for $i\ge1$.

Consider the unit locus with its interior removed, $$W=\{e=1\}\setminus\operatorname{int}\{e=1\}.$$ Near the branch singleton, $W$ consists precisely of the ordinary singletons. Each is approached by two-point ordinary configurations with $e>1$; configurations of $n$ distinct ordinary points are interior to the unit locus, and those containing the branch have $e>1$. Thus the closure of $W$ is the $r$-star. In an open product rectangle write $A'=A_1\setminus\operatorname{int} A_1$ and $B'=B_1\setminus\operatorname{int} B_1$, restricted to the factor neighborhoods. Then $$W=(A'\times B_1)\cup(A_1\times B').$$ If distinct $x_i\in A'$ tend to $x_0$, an arc in the interior of $B_1$ gives disjoint arcs in the punctured star whose endpoints have distinct limits, again impossible. Likewise $B'$ has no sequence of distinct points tending to $y_0$. After shrinking the rectangle, each primed set consists at most of its center. One of these centers is present since $W$ accumulates there; the other cannot be present since $e(x_0,y_0)>1$. Say $A'=\{x_0\}$, $B'=\varnothing$. By density of $B_1$, the closure of $W$ in the rectangle is $\{x_0\}\times V$ with $V$ the second factor neighborhood. Its germ is an $r$-star, so $\beta(y_0)=r-1=a$. As $\alpha(x_0)=1$, this contradicts the strictly larger computed value at the branch singleton.

#### The circle and the arc.

For even $n\ge4$ the zero locus in $F_n(S^1)$ is exactly the circle of singletons. If $\alpha(x)=0$, then $\{x\}\times B$ lies in this circle; the other possibility interchanges factors. Thus $B$ is a circle or an arc. It cannot be a circle, since $F_n(S^1)$ is simply connected for $n\ge3$ (Tuffley 2002), whereas each factor is a retract. If $B$ is an arc, taking its endpoint gives $\beta=0$ and embeds $A$ in the singleton circle too. Two arcs or circles cannot have a product containing an open $n$-cell for $n\ge4$.

For odd $n\ge5$ the locus $W$ is precisely the singleton circle and is closed. It is nonempty, so, exchanging factors if necessary, take $x\in A'$. Then $\{x\}\times B_1\subset W$, hence $\{x\}\times B\subset W$. A circle factor is again impossible, and an arc factor would give points with zero local Euler value where the computation gives positive values everywhere. Finally Schori’s decomposition $F_n([0,1])\cong[0,1]\times\operatorname{cone}(D_{n-2})$ supplies the affirmative case, with $D_{n-2}$ the configurations containing both endpoints. Together with Castañeda Alvarado’s order-two theorem this proves the classification.

# AI Usage

OpenAI Dot developed the local Euler calculation, the product obstruction at order three, and the zero and unit locus arguments at higher orders, and wrote this note.

# AI Reviewers

A separate OpenAI Dot run checked the Euler sums, the use of relative Künneth to control the homology of arbitrary factors, the finite-star length argument, the higher-order coefficient and parity calculations, and the circle and arc cases. It checked the scope against Castañeda Alvarado’s original question. No Lean or human verification is claimed.





Andersen, Robert N., M. M. Marjanović, and Richard M. Schori. 1993. “Symmetric Products and Higher Dimensional Dunce Hats.” *Topology Proceedings* 18.





Borsuk, Karol, and Stanisław Ulam. 1931. “On Symmetric Products of Topological Spaces.” *Bulletin of the American Mathematical Society* 37: 875–82. <https://doi.org/10.1090/S0002-9904-1931-05290-3>.





Bott, Raoul. 1952. “On the Third Symmetric Potency of $S_1$.” *Fundamenta Mathematicae* 39: 264–68. <https://doi.org/10.4064/fm-39-1-264-268>.





Castañeda Alvarado, Enrique. 2004. “Symmetric Products as Cones and Products.” *Topology Proceedings* 28 (1): 55–67.





Castañeda, Enrique, and Alejandro Illanes. 2006. “Finite Graphs Have Unique Symmetric Products.” *Topology and Its Applications* 153: 1434–50. <https://doi.org/10.1016/j.topol.2005.04.006>.





Corona-Vázquez, Florencio, Russell Aarón Quiñones-Estrella, Javier Sánchez-Martínez, and Hugo Villanueva. 2018. “Embedding Products into Symmetric Products of Finite Graphs.” *Topology and Its Applications* 241: 162–71.





Tuffley, Christopher. 2002. “Finite Subset Spaces of $S^1$.” *Algebraic & Geometric Topology* 2: 1119–45.




