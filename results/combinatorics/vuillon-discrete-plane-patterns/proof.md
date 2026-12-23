# Original questions

A normalized pattern is the array $$\bigl(\lfloor a i+b j+c\rfloor\bigr)_{0\le i<m,\ 0\le j<n},
 \qquad 0\le a,b\le1,\quad 0\le c<1.$$ This is the naive discrete-plane height convention, up to reversing the sign of the heights (Domenjoud et al. 2012, Definition 1). Taking any position in a plane merely changes the effective offset $c$ after subtracting the height at that position. The count is over all planes, not over positions within a fixed plane. Vuillon wrote:

> The general enumeration of the rectangular factors of size $m\times n$, with $m$ and $n$ in $\mathbb N$, occurring in at least one discrete plane is still an open problem. *Vuillon, seminar abstract, 22 April 2010 (Vuillon 2010, 14); reiterated in (Domenjoud et al. 2012, sec. 6).*

Khoshnoudirad and Talbot also asked about the optimal power for the number of Farey vertices (Khoshnoudirad and Talbot 2015, sec. 1); their numerical evidence suggested degree six. The corrected analysis (Khoshnoudirad 2016, sec. 5) left open whether the square order is six or smaller. A Farey line has equation $ia+jb+k=0$, with $i,j,k$ integral, $(i,j)\ne(0,0)$, $|i|\le m$, $|j|\le n$, and at least two intersections with the boundary of $[0,1]^2$. The set $FV(m,n)$ consists of the pairwise intersections of distinct such lines in the square.

# Exact count

Let $P_{m,n}$ denote the pattern count. Put $$V=\{(1,0,0),(0,1,0)\}\cup
   \{(i,j,1):0\le i<m,\ 0\le j<n\}.$$ Enumerate all $q=1,\ldots,2mn$ and $u,v,s\in\{0,\ldots,q-1\}$ with $\gcd(q,u,v,s)=1$. For $p=(u,v,s)/q$, let $V_p$ consist of $w\in V$ with $w\cdot p\in\mathbb Z$. Retain only tuples for which $\operatorname{rank}V_p=3$. For each retained tuple let $\mathcal L_p$ be the distinct planes through the origin spanned by pairs in $V_p$. Then $$\label{eq:exact}
 P_{m,n}=\sum_p\left(1-|V_p|+
            \sum_{L\in\mathcal L_p}(|V_p\cap L|-1)\right).$$ This is a finite polynomial-time arithmetic summation in $m,n$. There are $O((mn)^4)$ candidate tuples and at most $O((mn)^2)$ pairs per tuple. One can group pairs by their primitive cross product, identifying opposite signs.

Every pattern can be realized off the seams and integer-level planes. Increase $c$ by a sufficiently small $\eta>0$, keeping $c<1$, and move $a,b$ into $(0,1)$ with $m|\Delta a|+n|\Delta b|<\eta/2$. All the affine values increase strictly by at most $3\eta/2$, so choosing $3\eta/2$ below their positive forward distances to the next integer preserves all floors. Rational parameters consequently give the same patterns.

In the torus $\mathbb R^3/\mathbb Z^3$, remove the walls $w\cdot p=0\pmod1$ for $w\in V$. These include the three seams. Within the open cube, each height vector is characterized by open affine slab inequalities, so each nonempty region for one vector is a single chamber, an open three-dimensional convex cell. Its compactly supported Euler characteristic is $-1$.

By Smith normal form, an intersection of walls of rank $k$ is a finite union of $(3-k)$-dimensional tori. For $k<3$ its Euler characteristic vanishes. For rank three it is a finite set. Every individual point has denominator dividing the determinant of some independent triple of active normals. The bound $2mn$ holds: for three grid normals the determinant is the signed double area of a triangle in the grid, and with seam normals it is a coordinate difference or $\pm 1$. Thus the tuple list finds each relevant point exactly once. Euler characteristic inclusion–exclusion shows that a point contributes to the chamber count the negative of the alternating sum over its full-rank active subsets. The alternating sum over all subsets is zero. Its rank-zero, rank-one and rank-two portions are $1$, $-|V_p|$, and $\sum_L(|V_p\cap L|-1)$, respectively. The last equality holds because subsets spanning a specific plane contribute $\sum_{j=2}^{r}(-1)^j\binom rj=r-1$ for $r=|V_p\cap L|$. The directions are nonparallel, so these exhaust the lower-rank subsets. This proves <a href="#eq:exact" data-reference-type="eqref" data-reference="eq:exact">[eq:exact]</a>.

Each summand in <a href="#eq:exact" data-reference-type="eqref" data-reference="eq:exact">[eq:exact]</a> is positive and at most the number of independent triples in $V_p$. Start with three independent normals, whose weight is one. When a new normal is added, the old normals split into $d$ distinct planes through it. Each plane increases the plane sum by one, so the net change is $d-1\ge0$. Pairing a representative of one class with a representative of each other class gives at least $d-1$ newly independent triples. Each triple has at most $2mn$ common toric points, so $P_{m,n}\le2mn\binom{mn+2}3=O((mn)^4)$. For Farey vertices there are $O(mn)$ possible integer normal vectors. Every pair of independent normals has at most $2mn$ common points on the two-dimensional torus, by its determinant, and each toric point has at most four representatives in the closed square. Thus $|FV(m,n)|=O((mn)^3)$.

# Sharp lower bounds

Choose a sufficiently small absolute $\gamma>0$, set $\epsilon=\gamma^{3/4}$, and write $Q=\lfloor\gamma mn\rfloor$. First assume the smaller width exceeds a fixed constant depending on $\gamma$. Consider $Q\le q\le 2Q$ and primitive slope pairs $(u/q,v/q)$ with $0\le u,v<q$ and $\gcd(u,v,q)=1$. Their common least denominator is $q$, so these slopes are distinct. There are $\gg Q^3$ of them since at least $q^2(1-\sum_{j\ge2}j^{-2})$ pairs are primitive for each $q$.

Call a slope bad if a nonzero $(i,j)\in\mathbb Z^2$ satisfies $$|i|\le\epsilon m,\qquad |j|\le\epsilon n,\qquad
 iu+jv\equiv0\pmod q.$$ Count bad slopes without requiring primitivity. For a fixed $(i,j)$ the congruence has $q\gcd(i,j,q)$ solutions $(u,v)\bmod q$, by the image size of a homomorphism. For $ij\ne0$, expand the gcd as $\sum_{d\mid i,j,q}\varphi(d)$. There are at most $4\epsilon^2 mn/d^2$ choices for a nonaxis pair divisible by $d$ and $\sum_{Q\le q\le2Q,\ d\mid q}q\le 4Q^2/d$. The total nonaxis count is at most $$16\epsilon^2 mn\,Q^2\sum_{d\ge1}\frac{\varphi(d)}{d^3}
 =O(\epsilon^2 mn Q^2).$$ For an axis vector $(i,0)$, the residue $u$ has additive order $d\le\epsilon m$. For each $q$ divisible by $d$ there are $\varphi(d)$ such $u$ and $q$ choices for $v$. The corresponding bound is $4Q^2\sum_{d\le\epsilon m}\varphi(d)/d\le4\epsilon m Q^2$, and likewise $4\epsilon nQ^2$ for the other axis. Dividing by $Q^3$ bounds the combined bad count relative to $Q^3$ by $$O\left(\sqrt{\gamma}+
   \frac{\epsilon}{\gamma}\left(\frac1m+\frac1n\right)\right).$$ Choose $\gamma$ small first and then the minimum width large. At least a fixed proportion of primitive pairs are good.

For each good slope partition the sites $(i,j)$ by the residue of $iu+jv$. After scaling coordinates by $(1/m,1/n)$ the sites in a class are pairwise more than $\epsilon$ apart in supremum norm. Any class has $O(\epsilon^{-2})$ sites by a square mesh. A collinear class has at most $1+1/\epsilon$ sites: use the coordinate with the larger absolute direction component to measure distance along its line. All collinear classes together account for at most $2Q(1+1/\epsilon)<mn/2$ sites for the same sufficiently small $\gamma$. Thus each good slope has $\gg mn$ classes with noncollinear triples.

For each such class choose the residue $s$ that cancels its common value. Then $(u,v,s)/q$ is a full-rank toric point, with three independent normals from its noncollinear triple. Distinct classes and slopes give distinct points, each with weight at least one in <a href="#eq:exact" data-reference-type="eqref" data-reference="eq:exact">[eq:exact]</a>. This proves $P_{m,n}\gg(mn)^4$. Every good slope also gives a Farey vertex: subtract the congruence at one of the three sites from the other two. This yields two independent allowed lines. The slope is in the open square, since a zero coordinate would give a short axis relation. Therefore $|FV(m,n)|\gg(mn)^3$.

The lower bounds extend to thin rectangles. When $2\le\min(m,n)$ is below the fixed width threshold, use monotonicity under restriction and the exact two-row formula of (Domenjoud et al. 2012, Theorem 6), whose totient sum has order $\max(m,n)^4$. For Farey vertices it suffices to take width one. For each reduced $v/q$ with $2\le q\le n$, the line $qb=v$ meets allowable lines $a+jb=k$, $0\le j<q$, at the $q-1$ interior points with $a=r/q$, $1\le r<q$. The resulting sum $\sum_{q=2}^n(q-1)\varphi(q)$ has order $n^3$. Both totient estimates follow from $\sum_{j\le x}\varphi(j)\asymp x^2$. The bounded remaining sizes have positive counts. This proves both sharp orders.

# Related work

Daurat, Tajine and Zouaoui obtained bounds with square powers six and eight (Daurat, Tajine, and Zouaoui 2009, Corollaries 14 and 18). Domenjoud, Jamet, Vergnaud and Vuillon determined the count at width two and suggested an Euler-characteristic approach for general width (Domenjoud et al. 2012). Khoshnoudirad and Talbot made the general chamber correspondence explicit (Khoshnoudirad and Talbot 2015); their Farey discussion and the later erratum (Khoshnoudirad 2016) left the optimal order undecided. The earlier degree-five bound up to logarithms for vertices was withdrawn in the erratum. The torus region-count principle is a special case of Moci’s arithmetic Tutte evaluation (Moci 2012, sec. 5). Here the local arithmetic sum and the separated-residue argument give an exact enumeration and the sharp orders, not asymptotic equivalents or leading constants.

# AI Usage

OpenAI Dot developed the bounded-denominator chamber sum and primitive-slope separation argument, compared both with the original and corrected literature, and checked the formula against the known two-row values.

# AI Reviewers

An independent OpenAI review checked the exact original scope, torus Euler signs and local weights, primitive-slope divisor count, noncollinear residue packing, and thin-rectangle reductions.





Daurat, Alain, Mohamed Tajine, and Mahdi Zouaoui. 2009. “About the Frequencies of Some Patterns in Digital Planes. Application to Area Estimators.” *Computers & Graphics* 33 (1): 11–20. <https://doi.org/10.1016/j.cag.2008.11.001>.





Domenjoud, Eric, Damien Jamet, Damien Vergnaud, and Laurent Vuillon. 2012. “Enumeration Formula for $(2,n)$-Cubes in Discrete Planes.” *Discrete Applied Mathematics* 160 (15): 2158–71. <https://doi.org/10.1016/j.dam.2012.05.029>.





Khoshnoudirad, Daniel. 2016. “Erratum to a Further Study for the Upper Bound of the Cardinality of Farey Vertices and Applications in Discrete Geometry.” *Journal of Algebra Combinatorics Discrete Structures and Applications* 3 (2): 105–23. <https://doi.org/10.13069/jacodesmath.00924>.





Khoshnoudirad, Daniel, and Hugues Talbot. 2015. “A Complete Characterization of the $(m,n)$-Cubes and Combinatorial Applications in Imaging, Vision and Discrete Geometry.” *AKCE International Journal of Graphs and Combinatorics* 12 (2–3): 229–37. <https://doi.org/10.1016/j.akcej.2015.11.020>.





Moci, Luca. 2012. “A Tutte Polynomial for Toric Arrangements.” *Transactions of the American Mathematical Society* 364 (2): 1067–88. <https://doi.org/10.1090/S0002-9947-2011-05491-7>.





Vuillon, Laurent. 2010. “On the Number of Local Configurations on Sturmian Words and Discrete Planes.” Combinatorics and Graph Theory seminar abstract collection, UPC, p. 14, 22 April 2010. <https://combgraph.upc.edu/en/Courses%20and%20seminars/abstracts-2009-2010>.




