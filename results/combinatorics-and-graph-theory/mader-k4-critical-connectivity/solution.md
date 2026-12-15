# A Four-Clique in Every Graph of Criticality at Least Twenty

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

Mader asked whether sufficiently high criticality for vertex connectivity forces a four-clique. We prove that criticality twenty suffices. After removing a triangle, every set of at most eight vertices lies in the boundary of a small fragment. In a graph without a four-clique, these boundaries are nearly independent. We assign to each vertex a second vertex that prevents a covering boundary from passing through a group of intersecting fragments. Applying this assignment to a walk of length three gives a contradiction.

## 1. The question and the reduction

All graphs are finite, simple and undirected. Write $\kappa(G)$ for vertex connectivity, with $\kappa(K_m)=m-1$. A graph is $\ell$-critically $k$-connected if $1\le\ell\le k$ and

$$
 \kappa(G-X)=k-|X|\qquad (X\subseteq V(G),\ |X|\le\ell).
$$

For a noncomplete graph of connectivity $k$, this says that every set of at most $\ell$ vertices is contained in a separating set of size $k$. Indeed a minimum cut after deleting $X$ extends by $X$ to such a cut, and conversely deleting $X$ can lower connectivity by at most $|X|$. There is no connectedness requirement on $X$.

Kriesell [2, Conjecture 3.8], citing Mader [1], asks whether some fixed $\ell$ forces a $K_4$ for every $k$. We answer this question affirmatively.

**Theorem 1.** Every $20$-critically $k$-connected graph contains a $K_4$.

This is an existence result for an absolute threshold. It does not determine its smallest value: the octahedral graph $K_{2,2,2}$ shows that two does not suffice. The separate clique-critical conjecture of Mader [2, Conjecture 5.4] is not addressed.

In a graph of connectivity $h$, a *fragment* is a union of at least one but not all components left by deleting some $h$-vertex cut. Write $N(F)$ for the external neighborhood of $F$, $C_F=F\cup N(F)$ and $F^*=V\setminus C_F$. Equivalently, $F,F^*$ are nonempty and $|N(F)|=h$. Indeed every vertex of the cut must have a neighbor on each side, by minimality. In particular $F^*$ is a fragment with the same boundary and $(F^*)^*=F$. An *atom* is a fragment of minimum cardinality. We use Su's atom bound [3], in the form of Kriesell [2, Theorem 3.6]: a noncomplete $r$-critically $h$-connected graph has an atom of size at most $h/(2r)$.

Suppose that $G$ contradicts the theorem. It is noncomplete since $k\ge20$. It has a triangle: for any edge $uv$, take an atom of $G-\{u,v\}$, which is noncomplete and $18$-critically $(k-2)$-connected. The vertex of a singleton atom must be adjacent in $G$ to both $u$ and $v$ by the minimum degree. Otherwise the atom has an internal edge, since each component of a fragment is a fragment. With $a$ the atom size and $h'=k-2$, the endpoints have at least $2(h'+1)-(h'+a)-2=h'-a>0$ common neighbors: their closed neighborhoods lie in the same set of size $h'+a$, and $a\le h'/36$.

Fix a triangle with vertex set $T$ and put

$$
 H=G-T,\qquad h=k-3,\qquad n=|V(H)|,\qquad s=h/18.
$$

Then $H$ is $17$-critically $h$-connected and has no singleton fragment. Indeed a vertex of degree $h$ in $H$ would have to be adjacent in $G$ to all of $T$, giving a $K_4$. Also $n\ge3h/2$: if $H$ has a triangle, its vertices have degree sum at least $3h$ and each vertex has at most two neighbors in the triangle. Otherwise the endpoints of an edge have disjoint open neighborhoods.

Call a fragment of $H$ *small* if its size is at most $s$. Every set $X\subset V(H)$ of at most eight vertices lies in the boundary of a small fragment. In fact $H-X$ is $(17-|X|)$-critically $(h-|X|)$-connected and noncomplete, since the difference between order and connectivity is unchanged from $G$. By Su's bound an atom there has size at most

$$
 \frac{h-|X|}{2(17-|X|)}\le s .
$$

Its cut extends by $X$ to an $h$-cut of $H$, with that atom still a fragment. Henceforth all fragments and neighborhoods refer to $H$.

## 2. A vertex excluded from nearby boundaries

We record two basic rules for minimum cuts. The function $b(Z)=|N(Z)|$ is submodular, since it is the size of a union of closed neighborhoods minus $|Z|$. Whenever $Z$ and $Z^*$ are nonempty, $b(Z)\ge h$.

**Lemma 2.** If fragments $E,F$ satisfy $E\cap F\ne\varnothing$ and $E^*\cap F^*\ne\varnothing$, then $E\cap F$ and $E\cup F$ are fragments. If $E\cap F^*$ and $F\cap E^*$ are both nonempty, they too are fragments.

*Proof.* In the first case each boundary has size at least $h$ and their sizes sum to at most $b(E)+b(F)=2h$. In the second case apply the first assertion to $E,F^*$ and to $F,E^*$, using $(F^*)^*=F$ and $(E^*)^*=E$. These arguments also allow coincident boundaries. ∎

Every small fragment $E$ contains an edge because there are no singleton fragments. It contains no triangle: three vertices in $E$ have closed neighborhoods of size at least $h+1$ inside $C_E$, so the intersection has size at least $h+|E|-3(|E|-1)>3$. Thus any triangle in $E$ would have a common neighbor outside the triangle and form a $K_4$ with it. For an edge $uv$ of $E$, fix the set $I_E$ of common neighbors of $u,v$. This set is independent since $H$ contains no $K_4$, and is contained in $N(E)$ since $E$ contains no triangle. Moreover,

$$
 |N(E)\setminus I_E|\le |E|-2.                                      \tag{1}
$$

Indeed $d_H(u)\ge h+1$ since degree $h$ would give a singleton fragment. Thus $u$ misses at most $d_E(u)-1$ vertices of $N(E)$, where $d_E$ is degree within $E$. The same holds for $v$, and $d_E(u)+d_E(v)\le|E|$ by triangle-freeness.

For small fragments set $d(E,F)=|C_E\triangle C_F|$. This satisfies the triangle inequality. Intersecting small fragments have $d(E,F)\le2s$, since the closed neighborhood of a common vertex lies in $C_E\cap C_F$. A useful consequence of (1) is

$$
 d(E,F)\le13s\quad\Longrightarrow\quad F\cap I_E=\varnothing.          \tag{2}
$$

Indeed $|C_F\setminus I_E|\le 13s+|C_E\setminus I_E|\le15s<h$. A vertex of $F\cap I_E$ would have all its neighbors in this set by independence.

**Lemma 3.** Let $E$ be an inclusion-minimal fragment of size at most $s$, and $F$ a small fragment with $d(E,F)\le13s$. If $N(F)$ meets $E$ then $|F|<|E|$.

*Proof.* First $E\cap F=\varnothing$. Otherwise $|C_E\cup C_F|\le h+2s<n$, and Lemma 2 gives a fragment $E\cap F$ strictly contained in $E$, since $N(F)$ meets $E$.

Suppose $W=F\cap E^*$ is nonempty. Then $E\cap F^*$ must be empty by the second part of Lemma 2 and minimality of $E$. Thus $E\subseteq N(F)$. No vertex of $W$ has a neighbor in $E$, and the vertices of $F$ outside $W$ lie in $N(E)$. It follows that

$$
 N(W)\subseteq (N(F)\setminus E)\cup(F\cap N(E)).
$$

The boundary of $W$ has size at least $h$ since $E$ is outside $C_W$. Hence $|F\cap N(E)|\ge|E|$, impossible by (1) and (2). So $F\subseteq N(E)$, and (1) and (2) now give $|F|\le|E|-2$. ∎

For each vertex $v$ in a small fragment, fix such a fragment $A_v$. Among small fragments $F_0$ with $d(A_v,F_0)\le6s$ choose one of minimum cardinality. Take an inclusion-minimal fragment $E$ inside $F_0$ and mark any $w(v)\in E$. Then

$$
 d(A_v,F)\le6s\quad\Longrightarrow\quad w(v)\notin N(F)                \tag{3}
$$

for every small $F$. Indeed $C_E\subseteq C_{F_0}$, so $d(E,F_0)\le s$ and $d(E,F)\le s+6s+6s=13s$. If $w(v)$ were in $N(F)$, Lemma 3 would give $|F|<|E|\le|F_0|$, a contradiction. For the remaining vertices put $w(v)=v$.

## 3. Covering walks of length three

Choose a maximal collection $S_1,\ldots,S_m$ of pairwise disjoint small fragments. For each $i$ put

$$
 U_i=\bigcup\{F:F\text{ is a small fragment with }F\cap S_i\ne\varnothing\}.
$$

We have $|N(U_i)|\le h$. Start with $S_i$ and add the other fragments one at a time. If $U$ is the union so far and $F$ is added, then $U\cap F$ is nonempty and has $F^*$ outside its closed neighborhood. Thus $b(U\cap F)\ge h$, and submodularity gives $b(U\cup F)\le b(U)$. We do not need to assume that $U_i$ is a fragment.

By (2), $U_i$ misses $I_{S_i}$, which therefore lies in $N(U_i)$ because $S_i\subseteq U_i$. In particular

$$
 N(U_i)=I_{S_i}\sqcup D_i,\qquad |D_i|\le |S_i|,
                                                                  \tag{4}
$$

where $I_{S_i}$ is independent.

Consider any walk $v_1v_2v_3v_4$ in $H$, allowing repeated vertices. The set of its vertices and their marks $w(v_j)$ has size at most eight. By Section 1 some small fragment $F$ has all of them in $N(F)$. Choose $i$ with $S_i\cap F\ne\varnothing$ by maximality. No walk vertex $v$ can be in $U_i$: if it were, some small $F'$ containing $v$ would meet $S_i$. The consecutive members of the list

$$
 A_v,\quad F',\quad S_i,\quad F
$$

intersect, so $d(A_v,F)\le6s$, contradicting (3). Each walk vertex is therefore outside $U_i$ but adjacent to $F\subseteq U_i$. We conclude that every walk of length three is contained in some $N(U_i)$.

Start a random walk at a uniform vertex and at each step choose a uniformly random neighbor. Fix $i$. For $v_1,v_2$ both to lie in $N(U_i)$, at least one must be in $D_i$. The probability is at most

$$
 \frac{|D_i|}{n}+\frac{|N(U_i)|}{n}\frac{|D_i|}{h}
 \le\frac{2|S_i|}{n}.
$$

Here the second term requires $v_1\in N(U_i)$ before the step to $v_2\in D_i$. Conditional on the first two vertices, the probability that $v_3,v_4$ both lie in $N(U_i)$ is at most $2|S_i|/h$: each has conditional probability at most $|D_i|/h$ of landing in $D_i$ given its predecessor. Consequently

$$
 1\le\sum_i\frac{4|S_i|^2}{nh}
 \le\frac{4s}{nh}\sum_i |S_i|\le\frac{4s}{h}=\frac29.
$$

The contradiction proves Theorem 1.

## AI Usage

OpenAI Dot developed the proof and drafted this note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

[1] W. Mader, On $k$-critically $n$-connected graphs, in *Progress in Graph Theory* (Waterloo, 1982), Academic Press, 1984, pp. 389–398. The question is cited in [2, Conjecture 3.8, reference 55].

[2] M. Kriesell, [Minimal connectivity](https://arxiv.org/abs/1101.2357), arXiv:1101.2357 (2011), pp. 5, 7–8, [Theorem 3.6 and Conjecture 3.8](https://arxiv.org/pdf/1101.2357#page=8).

[3] J. Su, [Proof of Mader's conjecture on $k$-critical $n$-connected graphs](https://doi.org/10.1002/jgt.10164), *J. Graph Theory* 45 (2004), 281–297.

