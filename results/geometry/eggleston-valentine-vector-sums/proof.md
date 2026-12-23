# Original questions

Eggleston proved that the vector sum of two compact planar $3$-convex sets is $5$-convex and that the self-sum of a connected compact planar $3$-convex set is $4$-convex (Eggleston 1982). The publisher summary asks:

> “It is an open question whether or not they are true in 3-dimensional space.” *Eggleston, [publisher summary (1982)](https://doi.org/10.1017/S0305004100059636)*

The same summary mentions Calvert’s intersection theorem. Its preceding plural assertion about failure in four dimensions is not read here as a separate assertion about the self-sum. Croft, Falconer, and Guy state the mixed-sum question explicitly in §A38 (Croft, Falconer, and Guy 1991); Calvert later discusses the intersection problem separately (Calvert 2016). We prove the two sum statements below and do not address intersections.



**Theorem 1**. *The smallest universal mixed-sum parameter for two compact $3$-convex sets in $\mathbb R^d$ is $5$ for $d=1,2$, and $6$ for $d\ge3$. In dimension $3$ the counterexamples to $5$-convexity can be connected and have interior. For every $3$-convex set $S$ in any real vector space, $S+S$ is $4$-convex. This bound is sharp even for compact connected sets with interior in every Euclidean dimension at least two.*



# Two rational $3$-convex stars

Take these two lists of tips, each indexed modulo five: $$\begin{split}
 a&=((-2,-1),(0,-2),(2,0),(1,2),(-1,1)),\\
 b&=((-1,-3),(1,-3),(2,2),(0,4),(-2,0)).
\end{split}$$ For either list $p$, let $q_i$ be the intersection of the lines $p_i p_{i+2}$ and $p_{i+1}p_{i-1}$, let $C=\operatorname{conv}\{q_0,\dots,q_4\}$, and let $T_i=\operatorname{conv}\{q_{i-1},p_i,q_i\}$. The interior pentagons are $$\begin{split}
 q(a)&=((-6/13,-8/13),(2/5,-2/5),(8/13,6/13),(-1/4,3/4),(-3/4,1/4)),\\
 q(b)&=((-1/4,-7/4),(8/13,-4/13),(2/5,6/5),(-6/13,10/13),(-3/4,-5/4)).
\end{split}$$ Write $H_i$ for the left closed half-plane of $q_{i-1}q_i$. For $k=i,\dots,i+4$, substitution into $\det(q_i-q_{i-1},q_k-q_{i-1})$ gives signs $(0,+,+,+,0)$, and substituting the tips $p_k$ instead gives $(-,0,+,+,0)$, for both lists. Thus $C=\bigcap_i H_i$, and $p_i$ is outside exactly $H_i$. In particular $C\cup T_i=\operatorname{conv}(C\cup\{p_i\})$: each segment from $p_i$ to $C$ crosses the line of $H_i$ on the base edge of $T_i$. The spikes are attached to a convex pentagon along its edges and their exterior parts are disjoint, since for $j\ne i$ the triangle $T_j$ is in $H_i$. The resulting disk has boundary $p_0,q_0,p_1,q_1,\dots,p_4,q_4$.

For each $i$, the points $p_i,q_i,q_{i+1},p_{i+2}$ occur in this order on their common diagonal, as the displayed coordinates verify. This diagonal lies in $T_i\cup C\cup T_{i+2}$. For $j=i\pm2$, the whole convex hull of $C,p_i,p_j$ is in $C\cup T_i\cup T_j$: join a point of $C$ to a point of $[p_i,p_j]$, which is in one of the two convex sets $C\cup T_i$ and $C\cup T_j$. Therefore points in nonneighboring spikes see one another, as do points in the same spike and pairs having a point in $C$. Among three distinct spike indices some are nonneighbors. This proves $3$-convexity of both stars $A=C(a)\cup\bigcup_i T_i(a)$ and $B=C(b)\cup\bigcup_i T_i(b)$.

# Five mutually invisible points in the sum

Embed $A$ in the $xy$-plane and $B$ by $(z,y)\mapsto(0,y,z)$. The points formed by adding $a_i$ to $b_{2i\bmod 5}$ are $$z_0=(-2,-4,-1),\quad z_1=(0,0,2),\quad z_2=(2,0,-2),
 \quad z_3=(1,-1,1),\quad z_4=(-1,5,0).$$ A point $(X,Y,Z)$ is in $A+B$ precisely if $Y$ is in the sum of vertical slices $A_X$ and $B_Z$. The table gives a point $(1-t)z_i+tz_j$ outside $A+B$ on each segment. To compute a slice at $X$, intersect each boundary edge whose endpoint abscissae straddle $X$ using linear interpolation, sort the ordinates, and pair adjacent entries starting at the bottom. None of the sample abscissae is a vertex abscissa.



| $ij$ |   $t$   |      $Y$ |      $A_X$       |             $B_Z$              | Gap to $A_X+B_Z$ |
|:----:|:-------:|---------:|:----------------:|:------------------------------:|:----------------:|
|  01  |  $3/4$  |     $-1$ |   $[-5/8,5/6]$   |          $[3/4,13/8]$          |      $9/8$       |
|  02  |  $1/3$  |   $-8/3$ |   $[-2/3,8/9]$   |          $[-2/3,1/3]$          |      $4/3$       |
|  03  |  $1/4$  |  $-13/4$ | $[-13/16,-1/4]$  |         $[-13/6,3/4]$          |     $13/48$      |
|  04  |  $1/2$  |    $1/2$ |  $[-7/8,-1/2]$   |         $[-13/6,3/4]$          |      $1/4$       |
|  12  |  $1/6$  |      $0$ |   $[-2/3,4/3]$   |          $[8/9,5/3]$           |      $2/9$       |
|  13  |  $1/2$  |   $-1/2$ |   $[-3/8,3/2]$   |          $[7/6,7/4]$           |     $31/24$      |
|  14  |  $2/3$  |   $10/3$ |   $[-2/3,8/9]$   |  $[-8/3,-2/3]\cup[-2/9,4/3]$   |      $10/9$      |
|  23  | $11/12$ | $-11/12$ | $[-11/48,11/36]$ | $[-11/4,-5/4]\cup[-1/12,11/8]$ |      $1/36$      |
|  24  |  $1/4$  |    $5/4$ |  $[-3/16,1/4]$   |          $[-1/2,1/4]$          |      $3/4$       |
|  34  |  $2/3$  |      $3$ |    $[-1,7/9]$    |          $[-7/3,5/3]$          |      $5/9$       |



Every gap is positive. For example, in row $23$ the two sum intervals are $[-143/48,-17/18]$ and $[-5/16,121/72]$, so the gap would be lost if the slice were convexified.

Thickening $A$ along the $z$-axis and $B$ along the $x$-axis by sufficiently short closed intervals preserves the witnesses: the original sum is compact and the ten outside points have positive distance to it. Each thickened summand is a Cartesian product with an interval. This preserves $3$-convexity, since if two base points coincide or see one another their lifted segment is also present. The summands are compact, connected, and have interior. Products of this example with cubes give the same obstruction in each $d>3$, as projection preserves the witness of non-$5$-convexity.

For the upper bound, represent six distinct sum points as $a_i+b_i$. Color a pair red if its $a$-sites are invisible to each other, and blue otherwise, treating equal sites as visible. A red triangle contradicts $3$-convexity of the first summand. A blue triangle contains a pair whose $b$-sites see each other by $3$-convexity of the second, so the corresponding segment is present in the sum. The Ramsey fact $R(3,3)=6$ gives a monochromatic triangle, proving the upper bound. In dimensions one and two Eggleston’s upper bound is five (embed the line in the plane). It is sharp by $\{0,1\}+\{0,2\}$, four points with no segment.

# Why self-sums are different

Now all sites come from the same $3$-convex set. Represent four points of $S+S$ by four pairs of sites. Between two pairs, a perfect matching of visible pairs produces a whole sum segment. If no such matching exists, the $2$-by-$2$ bipartite graph of visibility has an isolated vertex on at least one shore: if every vertex has a neighbor, Hall’s conditions hold. This remains true when the two occurrences in a pair coincide; those sites see themselves.

If all six matchings fail, orient each pair of pairs from a shore with an isolated occurrence to the other shore, choosing one orientation if both are possible. A directed triangle would give three pairwise invisible sites by taking the three witnesses. Hence the orientation is a transitive tournament, because $A\to B\to C$ requires $A\to C$. Its source dominates all three others, so one of its two sites witnesses arrows to two of them. The arrow between those two pairs again supplies two sites that, with the source site, are pairwise invisible. This contradiction proves $4$-convexity.

Sharpness holds for the union of two triangles with common edge $[0,(-1,-1)]$ and third vertices $e_1,e_2$, respectively. The summand is $3$-convex by pigeonhole. On $x+y=1$ it has precisely $e_1,e_2$, so on $x+y=2$ its self-sum has only the three points $2e_1,e_1+e_2,2e_2$, with no full joining segment. Taking products with cubes gives the same sharpness example in higher dimensions.

# Related Work

Pentagram stars were already classical examples of $3$-convex sets (Eggleston 1975). The construction here places two such stars in transverse planes so the complementary tip obstructions survive addition in dimension three. The lower-dimensional mixed upper bound is Eggleston’s; the paper reports failure in dimension four. We did not find an earlier three-dimensional mixed-sum counterexample or a dimension-free self-sum proof in targeted searches, but make no absolute priority claim. We used the publisher’s summary for the exact question, not the inaccessible full 1982 article.

# AI Usage

OpenAI Dot developed the transverse-star construction, verified its ten rational slice computations, and derived the matching and tournament proof for self-sums.

# AI Reviewers

An independent OpenAI reviewer checked the original scope, both rational star constructions, all ten exclusions, preservation under thickening, and the self-sum argument. No formal verification is claimed.





Calvert, Ian. 2016. “Intersection of Valentine Convex Sets.” MathOverflow, question 242073. <https://mathoverflow.net/questions/242073/intersection-of-valentine-convex-sets>.





Croft, Hallard T., Kenneth J. Falconer, and Richard K. Guy. 1991. *Unsolved Problems in Geometry*. Springer. <https://doi.org/10.1007/978-1-4612-0963-8>.





Eggleston, Harold G. 1975. “A Proof of a Theorem of Valentine.” *Mathematical Proceedings of the Cambridge Philosophical Society* 77 (3): 525–28. <https://doi.org/10.1017/S0305004100051343>.





———. 1982. “Vector Sums of Valentine Convex Sets.” *Mathematical Proceedings of the Cambridge Philosophical Society* 92 (1): 17–19. <https://doi.org/10.1017/S0305004100059636>.




