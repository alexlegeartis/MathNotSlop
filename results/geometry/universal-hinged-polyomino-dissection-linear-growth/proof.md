# Linear Growth of Universal Hinged Polyomino Dissections (1999)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

Let $H(n)$ be the minimum number of pieces in a common hinged dissection of all $n$-ominoes, in the model allowing overlap during hinge motions but not in the final configurations. We prove that $H(n)\ge\lfloor(n+1)/4\rfloor$. Combined with the $(2n-2)$-piece construction of Demaine, Demaine, Eppstein and Friedman (1999), this gives $H(n)=\Theta(n)$. The lower bound already holds for an ordinary common dissection of two explicit polyominoes into connected pieces, without hinges. A straight bar forces each piece to fit into a strip of width one, while a comb forces many distinct pieces to reach its teeth. This determines the asymptotic order of growth asked for in Question 2 of the 1999 paper.

## Original question and model
A polyomino of size $n$, or $n$-omino, is a union of $n$ unit grid squares connected along edges. A common hinged dissection consists of finitely many polygonal pieces hinged at vertices; by rotation about the hinges it can be brought into each target polyomino. We use the so-called wobbly hinged model of [Demaine et al. (1999)](https://arxiv.org/abs/cs/9907018v1); [Demaine et al. (2005)](https://doi.org/10.1016/j.comgeo.2004.12.008), allowing overlap during motion but not between the interiors of pieces in final configurations. The original paper gives the common hinged dissection with $2n-2$ pieces for $n\ge2$ (Corollary 1 of [Demaine et al. (1999)](https://arxiv.org/abs/cs/9907018v1); Corollary 6 of [Demaine et al. (2005)](https://doi.org/10.1016/j.comgeo.2004.12.008)).

Question 2 in the 1999 paper first asks for the minimum number of pieces for pentominoes, and then asks:
> What about general $n$-ominoes as a function of $n$? We know of no nontrivial lower bounds.
>
> [Demaine, Demaine, Eppstein and Friedman (1999), Section 8, Question 2, p. 14.](https://arxiv.org/pdf/cs/9907018v1#page=14)
The expanded paper [Demaine et al. (2005)](https://doi.org/10.1016/j.comgeo.2004.12.008) repeats the question. We determine the sharp asymptotic order of the number of pieces, not its exact value at $n=5$ or at every $n$.

## A lower bound from a bar and a comb
**Theorem.**
For every $n\ge2$,
$$
 \max\{1,\lfloor(n+1)/4\rfloor\}\le H(n)\le2n-2.
$$
Also $H(1)=1$. Consequently $H(n)=\Theta(n)$.

For $n\ge3$ the lower bound holds already for an unhinged common dissection of two explicit $n$-ominoes into closed connected pieces, even if reflections of pieces are allowed.

*Proof.*
The upper bound is the construction of [Demaine et al. (1999)](https://arxiv.org/abs/cs/9907018v1); [Demaine et al. (2005)](https://doi.org/10.1016/j.comgeo.2004.12.008); the monomino requires only one piece. The lower bound is trivial for $n=2$. Let $n\ge3$ and put $m=\lfloor(n+1)/4\rfloor$.

Use the rectangular bar $R=[0,n]\times[0,1]$ as the first target. The second target is the comb
$$
 C=([0,n-2m]\times[0,1])\ \cup\
 \bigcup_{i=0}^{m-1}([2i,2i+1]\times[1,3]).
$$
Its trunk has $n-2m$ cells, and its $m$ teeth have two additional cells each. Since $4m-1\le n$, we have $n-2m\ge2m-1$, so every tooth is attached to the trunk. Thus $C$ is an edge-connected, hole-free $n$-omino, with a gap of width one between consecutive teeth. Mark the centers of the terminal cells,
$$
 p_i=(2i+1/2,5/2),\qquad 0\le i<m.
$$

Suppose the two targets admit a common dissection into connected pieces. Each piece fits in some strip of width one, since its copy in $R$ lies between the two parallel sides of that bar. This property is preserved by rigid motions and reflections. A strip of width one is of the form
$$
 \{z\in\mathbb R^2:t\le u\cdot z\le t+1\},
 \qquad u=(a,b),\quad a^2+b^2=1.
$$
We claim that no piece of the assembled comb can contain two marked points.

Suppose that a connected piece $P\subset C$ contains $p_i$ and $p_j$ with $i<j$. These points have horizontal separation $d=2(j-i)\ge2$. If the containing strip has unit normal $u=(a,b)$, then
$$
 d|a|\le1,\qquad |a|\le\frac12,\qquad |b|\ge\frac{\sqrt3}{2}.
$$
The first-coordinate projection of a connected set is an interval. Hence $P$ contains a point $q=(2i+3/2,y_0)$ on the vertical line through the gap immediately to the right of tooth $i$. Because $q\in C$, it follows that $0\le y_0\le1$.

The point $r=(2i+3/2,5/2)$ lies on the line segment $[p_i,p_j]$. The strip is convex, so it contains $r$, whether or not $r$ belongs to $P$. The difference of the scalar projections of $r$ and $q$ is
$$
 |u\cdot(r-q)|=|b|(5/2-y_0)
 \ge \frac{\sqrt3}{2}\frac32
 =\frac{3\sqrt3}{4}>1.
$$
This contradicts both points lying in a strip of width one. The claim follows.

Every marked point belongs to at least one piece, since the closed pieces cover $C$. Choose one covering piece for each marked point. The claim forces these $m$ pieces to be distinct, even if a marked point lies on a cut boundary. Thus any common dissection of $R$ and $C$ into connected pieces requires at least $m$ pieces. Every universal hinged dissection in particular has this property. Together with the known upper bound this proves the theorem.
∎

The obstruction does not rely on the number of vertices of any piece, nor on convexity of the pieces or particular hinge positions. Only connectedness and the rigid strip-width restriction are used. The lower bound also applies to collision-free hinged dissections, although the cited linear upper bound is for the original wobbly model.

## Related work and scope
The $(2n-2)$-piece upper bound is entirely due to Demaine et al. [Demaine et al. (1999)](https://arxiv.org/abs/cs/9907018v1); [Demaine et al. (2005)](https://doi.org/10.1016/j.comgeo.2004.12.008). Their discussion of dissections using whole squares contains lower observations for small polyominoes; those restrictions are not made here. [Frederickson (2002)](https://cs.purdue.edu/homes/gnf/book2.html) studies many concrete constructions and variants of hinge motion. His discussion of general dissection bounds [Frederickson (1997), Chapter 19 updates](https://cs.purdue.edu/homes/gnf/book/Booknews/ch19.html) attributes the classical diameter-ratio obstruction to Tarski. [Abbott et al. (2012)](https://doi.org/10.1007/s00454-010-9305-9), who established existence of hinged dissections for arbitrary finite collections of equal-area polygons even with collision-free motions, recall this obstruction in their introduction. For example, comparing the bar of $n$ cells with an approximately square $n$-omino gives a diameter-ratio lower bound of order $\sqrt n$. The comb argument improves this to linear order in the setting of universal $n$-omino dissections.

[Kranakis, Krizanc and Urrutia (2000)](https://doi.org/10.1023/A:1005292125553) establish linear lower bounds for dissections of regular polygons into squares; their angle arguments rely on convexity, unlike the comparison of the nonconvex comb and the bar here. [Bosboom et al. (2016)](https://arxiv.org/abs/1512.06706) use geometric constraints on connected pieces in their study of fewest-piece dissections of general orthogonal polygons. Their optimization problem and construction differ from the universal polyomino question.

The contribution here is the matching linear lower bound and hence the order of growth of the known construction. The exact universal minimum, its leading constant and the pentomino minimum are not determined.

## AI Usage
OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers
An independent OpenAI Dot reviewer checked the original question, the complete geometric proof and the related work.
