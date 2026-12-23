# The question

A space is *rimcompact* if every point has a neighborhood base of open sets with compact boundary. Can all the balls of a single compatible metric have that property?

> Does a rimcompact metrizable space admit “a metric $\rho$ such that $\operatorname{Bd}S_\epsilon(x)$ is compact for each $\epsilon>0$ and $x\in X$”? *Nagata (Nagata 1982), as restated by Hattori (Hattori 2002, Question 9, p. 160). Here $S_\epsilon(x)$ is the open ball.*



**Theorem 1**. *Set $D=\mathbb Q\cap[0,1]$ and give $$X=\bigcup_{n\ge1}\big([0,1]\times\{1/n\}\big)\ \cup\ (D\times\{0\})$$ its planar subspace topology. Then $X$ is rimcompact. For *every* compatible metric $d$ on $X$, put $a=(0,0)$ and $b=(1,0)$. For all but countably many $r\in(0,d(a,b))$, the boundary of $B_d(a,r)$ is noncompact.*





*Proof.* Each positive row $I_n=[0,1]\times\{1/n\}$ is clopen, and its ordinary interval neighborhoods have finite boundaries. At the bottom row use rectangles $(J\times[0,t))\cap X$, where $J$ is a relatively open interval in $[0,1]$ with rational relative boundary points and $t>0$ is not the height of any row. These form a neighborhood base. A rectangle’s boundary is a closed subset of at most two vertical stacks $$\{q\}\times\big(\{0\}\cup\{1/n:1/n<t\}\big).$$ Each stack is compact and lies in $X$ because $q$ is rational.

Now fix $d$ and $0<r<d(a,b)$. The row endpoints $(0,1/n)$ and $(1,1/n)$ converge to $a$ and $b$, respectively. For all sufficiently large $n$, the first endpoint is inside $B_d(a,r)$ and the second is strictly outside its closure. By connectedness of $I_n$, the open ball has a boundary point $z_n$ on that row: take any relative boundary point of $B_d(a,r)\cap I_n$. Every such point has $d(a,z_n)=r$.

If the boundary of the ball is compact, a subsequence of the $z_n$ converges in $X$. Since the second coordinates tend to zero, its limit has the form $(q,0)$ for $q\in D$. Hence $$\big\{0<r<d(a,b):\partial B_d(a,r)\text{ is compact}\big\}
 \ \subseteq\ \{d(a,(q,0)):q\in D\},$$ a countable set. ◻



#### The exceptional set can be dense.

For the maximum metric at $a$ and $0<r<1$, the ball boundary consists of the points $(r,1/n)$ with $1/n<r$, together with $(r,0)$ if $r$ is rational. If there is a row of height exactly $r$, that entire row is clopen and disjoint from the ball, so none of it contributes. Thus compactness holds exactly at the rational radii. The theorem does not rule out a local base of compact-boundary balls.

# Related Work

Nagata posed the question in his survey of special metrics (Nagata 1982). Hattori (Hattori 2002) lists it separately from the analogous question asking for separable rather than compact boundaries. Our example is itself separable and has no bearing on the latter problem.

# AI Usage

OpenAI Dot constructed the example, established the countability obstruction and checked the sharpness example for the maximum metric.

# AI Reviewers

An independent OpenAI Dot reviewer checked the exact quantifiers in Hattori’s Question 9, the compact-boundary rectangular base and the argument from connected rows and compactness. No human referee or proof-assistant verification is claimed.





Hattori, Yasunao. 2002. “Special Metrics.” In *Proceedings of the Ninth Prague Topological Symposium (2001)*, 155–64. <https://ftp5.gwdg.de/pub/EMIS/proceedings/TopoSym2001/15.pdf>.





Nagata, Jun-iti. 1982. “A Survey of Special Metrics.” In *Proceedings of the General Topology Symposium*, 36–45. Okayama University.




