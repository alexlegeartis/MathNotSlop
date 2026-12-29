# A single nonperiodic limit of periodic points on a locally compact space (2016)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

Archana, Chiranjeevi and Kannan asked whether the closure of the periodic points of a continuous self-map of a locally compact Hausdorff space can differ from the periodic-point set by a finite nonempty set. We construct a closed subset of the plane with a continuous self-map for which the periodic points are dense and exactly one point is nonperiodic. Finite disjoint unions realize every positive finite cardinality of the difference. We also show why the example cannot be a closed or proper map.

## Question

For a continuous map $f:X\to X$, write $P(f)=\{x\in X:f^n(x)=x\text{ for some integer }n\geq1\}$. In [*Dynamics on locally compact Hausdorff spaces*, Topology Proceedings 48 (2016), p. 324, Question 5.1](http://topology.nipissingu.ca/tp/reprints/v48/tp48022.pdf#page=17), M. Archana, P. Chiranjeevi and V. Kannan ask:

> Can $\overline{P(f)}\setminus P(f)$ be nonempty finite for some continuous self-map $f$ on a locally compact Hausdorff space?

The authors give a negative answer for compact Hausdorff spaces and for the noncompact ordinal space $\omega^2$; their Remark 2.2 explicitly leaves the general locally compact Hausdorff case open. We give an affirmative answer.

## A closed planar example

**Theorem 1.** There is a closed subspace $X\subset\mathbb R^2$ and a continuous self-map $f$ such that $P(f)$ is dense in $X$ and $X\setminus P(f)$ is a singleton. For every integer $r\geq1$, there is also a locally compact Hausdorff space and a continuous self-map with $\lvert\overline{P(f)}\setminus P(f)\rvert=r$.

**Proof.** Let $R=[0,\infty)\times\{0\}$ and $p=(-1,0)$. For each integer $n\geq1$, put


$$
p_n=(-1,1/n),\qquad q_{n,k}=(k/n,1/n)
 \quad(0\leq k\leq n^2).
$$


Our space is


$$
X=R\cup\{p\}\cup\{p_n:n\geq1\}
   \cup\{q_{n,k}:n\geq1,\ 0\leq k\leq n^2\}.
$$


It is closed in the plane. Indeed, the listed points at each positive height $1/n$ form a finite set. Along a convergent sequence with level indices tending to infinity, the heights tend to zero; subsequences of the $p_n$'s can only tend to $p$, and any finite limit of the $q_{n,k}$'s lies on $R$. Together with the closed set $R\cup\{p\}$, these observations account for every convergent sequence of points of $X$. Thus $X$ is locally compact Hausdorff. In fact, the inherited Euclidean metric on $X$ is proper: its closed bounded subsets are compact.

Define $f$ to fix $R$ pointwise and to send $p$ to $(0,0)$. On the points at height $1/n$, make a single cycle:


$$
p_n\longmapsto q_{n,0}\longmapsto q_{n,1}
 \longmapsto\cdots\longmapsto q_{n,n^2}
 \longmapsto p_n.
$$


Every such cycle has $n^2+2$ distinct points.

Every point at positive height is isolated in $X$, so continuity there is automatic. At $p$, the only other points that can approach $p$ are the $p_n$'s with $n\to\infty$, and


$$
f(p_n)=(0,1/n)\longrightarrow (0,0)=f(p).
$$


Now consider a point $x=(t,0)\in R$, $t\geq0$. Along the ray $f$ is the identity. If a sequence of positive-height points tends to $x$, then it is eventually of the form $q_{n,k}$, with $n\to\infty$ and $k/n\to t$. The terminal points $q_{n,n^2}=(n,1/n)$ escape to infinity, so eventually the approaching points have $k<n^2$. Consequently,


$$
f(q_{n,k})=(k/n+1/n,1/n)\longrightarrow(t,0)=f(x).
$$


This proves continuity on all of $X$. The jump returning each cycle to $p_n$ is made only at a point escaping to infinity, and does not interfere with continuity at any finite limit point.

By construction, every point other than $p$ is periodic. The point $p$ maps to a distinct fixed point, so it is not periodic. Since $p_n\to p$, we have $\overline{P(f)}=X$ and $\overline{P(f)}\setminus P(f)=\{p\}$.

A disjoint union of $r$ copies of the space, with the map acting on each copy as above, is locally compact Hausdorff and has exactly $r$ nonperiodic limit points of periodic points. $\square$

## Why a closed map cannot work

**Proposition 2.** If $g:Y\to Y$ is a continuous closed self-map of a topological space, then $\overline{P(g)}\setminus P(g)$ is either empty or infinite.

**Proof.** Let $P=P(g)$, $A=\overline P$, and $D=A\setminus P$. Since $g$ maps every periodic orbit cyclically onto itself, $g(P)=P$. Continuity implies $g(A)\subseteq A$. As $g$ is closed, $g(A)$ is a closed set containing $P$, and hence $g(A)=A$. Every element of $D$ therefore has a preimage in $A$. Such a preimage cannot belong to $P$, since the image of a periodic point is periodic. Thus $D\subseteq g(D)$. If $D$ were nonempty and finite, then $g(D)=D$ and $g$ would permute $D$. This would make all its points periodic, a contradiction. $\square$

In particular the proposition applies to continuous self-maps of compact Hausdorff spaces. It also applies to a continuous proper map between locally compact Hausdorff spaces, where proper means that the inverse image of every compact set is compact. Such a map is closed: for a closed set $C\subseteq Y$ and a point $y\notin g(C)$, choose a compact neighborhood $K$ of $y$. The set $C\cap g^{-1}(K)$ is compact, so its image is closed in the Hausdorff target. Removing that image from the interior of $K$ gives a neighborhood of $y$ disjoint from $g(C)$.

Although the planar example has a proper metric, the map $f$ itself is not closed or proper. The set $\{q_{n,n^2}:n\geq1\}$ is closed, as its points escape to infinity, whereas its image $\{p_n:n\geq1\}$ lacks its limit $p$.

## Related Work

The compact obstruction is due to Chiranjeevi (2012), as cited in Theorem 2.1 of Archana–Chiranjeevi–Kannan (2016). Our citation of the 2012 result follows that explicit attribution. Remark 2.2 of the latter article gives a tent-map example with one nonperiodic limit point on a space that is not locally compact, and Theorem 4.25 treats the noncompact ordinal $\omega^2$. Proposition 4.9 addresses continuous bijections on invariant subsets. Chiranjeevi's [subsequent article (2020)](https://www.tasc.org.in/images/pdf/frontiers-in-mathamatics.pdf#page=131), in particular Theorem 2.2 and the following results, treats this same ordinal, extensions of maps, and eventually periodic points. [Kannan and Gopal (2016)](https://doi.org/10.4995/agt.2016.4593) characterize periodic-point sets of homeomorphisms on compact metric spaces of finite derived length; the maps in that class are closed. The more recent work of [Perikala and Gupta (2026)](https://doi.org/10.4995/agt.23256) concerns transitivity in non-autonomous discrete systems on compact metric spaces. These results do not give a locally compact example for Question 5.1. The construction above uses a noncompact ray and finite cycles leaving every bounded region before their return. The literature examined did not reveal an earlier example for the exact question. The closed-map proposition is included to explain the relation to the known compact case.

## AI Usage

OpenAI Dot developed the planar construction and the closed-map argument, checked the original question and related literature, and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot instance independently verified the original question, closedness of the planar space, continuity of the map at every type of limit point, its exact periodic-point set, and the closed-map obstruction. It also checked the related work and scoped priority.

## References

1. M. Archana, P. Chiranjeevi and V. Kannan. [Dynamics on locally compact Hausdorff spaces](http://topology.nipissingu.ca/tp/reprints/v48/tp48022.pdf). *Topology Proceedings* 48 (2016), 309–325.
2. P. Chiranjeevi. Periodic points of continuous self maps on locally compact Hausdorff spaces. *Proceedings of Andhra Pradesh Akademi of Sciences* 14(2) (2012), 69–72.
3. P. Chiranjeevi. [Extendable continuous self maps and self homeomorphisms on subsets of $\omega^2$](https://www.tasc.org.in/images/pdf/frontiers-in-mathamatics.pdf#page=131). *The Special Issue of the Proceedings of Telangana Academy of Sciences* 1(1) (2020), 124–128.
4. V. Kannan and Sharan Gopal. Homeomorphisms on compact metric spaces with finite derived length. *Applied General Topology* 17(2) (2016), 129–137. [doi:10.4995/agt.2016.4593](https://doi.org/10.4995/agt.2016.4593).
5. Chiranjeevi Perikala and Rameshwari Gupta. Various notions of topological transitivity in non-autonomous discrete dynamical systems. *Applied General Topology* 27(1) (2026), article 23256. [doi:10.4995/agt.23256](https://doi.org/10.4995/agt.23256).
