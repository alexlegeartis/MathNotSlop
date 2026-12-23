# Nagata’s question

For a metric $d$, Nagata’s condition $(1)_\omega$ says that for every $x$ and every sequence $(y_i)$ there are distinct indices $i,j$ with $d(y_i,y_j)\le d(x,y_j)$. The indices can be exchanged: failure requires a distance strictly greater than *both* radii for every pair.

> “Does every metrizable space $X$ admit a metric $\rho$ satisfying the condition $(1)_\omega$?” *Nagata (Nagata 1983), as restated by Hattori (Hattori 2010, Question 3); see also (Hattori 2002, Question 6, p. 159). The Prague symposium was held in 1981; its proceedings appeared in 1983.*



**Theorem 1**. *Let $X$ be a strongly infinite-dimensional compact metrizable space. For every compatible metric $d$ and every sequence $\epsilon_i>0$, there exist $x,y_1,y_2,\ldots\in X$ with $0<r_i:=d(x,y_i)<\epsilon_i$, $r_{i+1}<r_i/2$, and $$d(y_i,y_j)>\max\{r_i,r_j\}\qquad(i\ne j).$$ In particular no compatible metric on the Hilbert cube satisfies $(1)_\omega$.*



# Essential families and two elementary facts

In a compact metric space $K$, a *partition* between disjoint closed sets $A,B$ is a closed $P$ such that $K\setminus P$ is the union of disjoint open sets containing $A$ and $B$, respectively. A sequence of such pairs $(A_i,B_i)$ is *essential* if every selection of partitions $P_i$ between the respective pairs has nonempty total intersection. Existence of an infinite essential family defines strong infinite-dimensionality (Engelking 1995). In the Hilbert cube the pairs of opposite coordinate faces are essential: given partitions, use continuous functions of opposite strict signs on the two sides with zero set equal to the partition. For the first $N$ functions, restrict to a slice obtained by fixing all later coordinates. The finite cube intermediate value theorem gives a common zero. Compactness now gives a point in all partitions.



**Lemma 1**. *If $H$ is a partition for the first pair of an infinite essential family on $K$, the other pairs restricted to $H$ constitute an essential family on $H$. If a strongly infinite-dimensional compactum is a finite closed union, at least one of its pieces is strongly infinite-dimensional.*





*Proof.* For closed $H\subseteq K$, any partition $P$ in $H$ between $A\cap H$ and $B\cap H$ extends to a partition between $A,B$ meeting $H$ exactly in $P$. Indeed use signed truncated distance to $P$ on the two sides in $H$ (use constants $-1,1$ if $P$ is empty). The resulting function is strictly negative on $A\cap H$ and strictly positive on $B\cap H$. By compactness these restricted values are bounded away from zero. Extend them over $A$ and $B$ separately by Tietze, staying in closed intervals of the prescribed strict sign; if a restriction is empty, take a constant. Paste on $H\cup A\cup B$ and apply Tietze once more. The zero set gives the desired partition.

An inessential tail on $H$ would thus give partitions on $K$ whose intersection misses $H$, contrary to essentiality after including the first partition $H$. For the second assertion, distribute the indices of an essential family among the finitely many closed pieces, giving each infinitely many indices. If none of the pieces were strongly infinite-dimensional, the assigned pairs restricted to each piece would have partitions with empty common intersection there. Extend them to $K$; their total intersection would miss every piece. ◻



# Choosing centers outside the previous balls



*Proof of Theorem <a href="#main" data-reference-type="ref" data-reference="main">1</a>.* At each stage keep a strongly infinite-dimensional compact $K$ contained in all previously chosen spheres and in the closure of their common *strict* exterior $O$. Initially $K=O=X$.

Take the first pair $A,B$ of an infinite essential family on $K$. Its two members are nonempty disjoint compact sets. Choose $0<r<d(A,B)/4$, also smaller than the next prescribed $\epsilon_i$ and half the last radius, if any. Since $A\subseteq\overline O$, finitely many open balls $B(c_1,r),\ldots,B(c_m,r)$ with centers in $O$ cover $A$, with each center within $r/4$ of $A$. Their closed balls miss $B$. In $K$ form the open set $$F=K\cap\bigcap_{\ell=1}^{m}\{z:d(c_\ell,z)>r\}.$$ It contains $B$, whereas $A$ misses its closure. Hence its boundary $L=\partial_K F$ is a partition between $A$ and $B$. By Lemma <a href="#restrict" data-reference-type="ref" data-reference="restrict">1</a>, $L$ is strongly infinite-dimensional. At each point of $L$, the minimum of the $m$ distances is $r$, so $L$ is the finite closed union of $L\cap\{d(c_\ell,\cdot)=r\}$. By the lemma, one of these pieces, $K'$, is strongly infinite-dimensional. Take the corresponding center $y=c_\ell$ as the next $y_i$, and set $r_i=r$.

For the next stage let $O'=O\cap\{d(y,\cdot)>r\}$. Every $u\in F$ belongs to $K\subseteq\overline O$ and satisfies the open inequality $d(y,u)>r$. Thus $u\in\overline{O'}$. Since $K'\subseteq\overline F$, we have $K'\subseteq\overline{O'}$ as required. This is why the construction uses the exterior boundary, not just an arbitrary slice of a sphere.

The successive nonempty compact sets are nested, so choose $x$ in their intersection. It is at distance $r_i$ from every $y_i$. For $i<j$, the center $y_j$ belongs to the strict exterior of the $i$th ball, whence $d(y_i,y_j)>r_i>r_j$. ◻



In fact every nonempty open subset of the Hilbert cube contains continuum many distinct possible base points, for any one compatible metric. Inside a basic open cylinder, fix its finitely many constrained coordinates and one further coordinate at $t\in[0,1]$. The remaining coordinates form a closed Hilbert cube. Apply the theorem within each of these disjoint subcubes.

# Related Work

Nagata’s question concerns a *choice* of a compatible metric. Hattori (Hattori 1986, 2010) gives a positive result for sequences with a subsequence bounded away from $x$; the constructed centers here converge to $x$. Collins, Kumari and Pestov (Collins, Kumari, and Pestov 2020, Example 5.10) exhibit infinitely many mutually excluding balls through $0$ for one Hilbert metric on a convergent sequence. A single such metric, or arbitrarily large finite examples in a given metric, would not answer the remetrization question. We do not characterize all spaces admitting $(1)_\omega$.

# AI Usage

OpenAI Dot developed the construction using strongly infinite-dimensional partitions, proved the strict-exterior induction, and drafted the note.

# AI Reviewers

An independent OpenAI Dot reviewer checked the signed partition extensions, essential-family arguments, finite closed union, exterior-closure induction and the quantifiers in Nagata’s question. No human referee or proof-assistant verification is claimed.





Collins, Benoı̂t, Sushma Kumari, and Vladimir G. Pestov. 2020. “Universal Consistency of the $k$-NN Rule in Metric Spaces and Nagata Dimension.” *ESAIM: Probability and Statistics* 24: 914–34. <https://doi.org/10.1051/ps/2020018>.





Engelking, Ryszard. 1995. *Theory of Dimensions: Finite and Infinite*. Heldermann.





Hattori, Yasunao. 1986. “On Special Metrics Characterizing Topological Properties.” *Fundamenta Mathematicae* 126: 133–45.





———. 2002. “Special Metrics.” In *Proceedings of the Ninth Prague Topological Symposium (2001)*, 155–64. <https://ftp5.gwdg.de/pub/EMIS/proceedings/TopoSym2001/15.pdf>.





———. 2010. “Around the Nagata’s Metrics.” *Scientiae Mathematicae Japonicae Online*. <https://www.jams.or.jp/scm/contents/e-2010-3/2010-24.pdf>.





Nagata, Jun-iti. 1983. “Topics in Dimension Theory.” In *General Topology and Its Relations to Modern Analysis and Algebra v: Proceedings of the Fifth Prague Topological Symposium, 1981*, 3:497–506. Sigma Series in Pure Mathematics. Heldermann.




