Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 1281

# When a free distributive lattice is a Boolean quotient (2017–2020)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First version dated 24 December 2026; revised 2 January 2027.

## Abstract

We prove that the free bounded distributive lattice $FD(n)$ is a Boolean orbit quotient exactly when $n\le2$, answering the quotient and age questions attributed to Pouzet and raised by Duffus (2017–2020). The threshold is unchanged if orbit equivalences are replaced by hereditary equivalences on finite subsets of an arbitrary ground set. The obstruction comes from small subsets and a saturated binary hierarchy.

Let $B(n)$ be the inclusion poset of all subsets of an $n$-element set, and $FD(n)=J(B(n))$ its downset lattice, including the empty downset. Duffus asks the quotient question in his BLAST 2017 abstract [1], p. 19, item (5) (indexed source, PDF inaccessible). His [ALGOS 2020 abstract, p. 2](https://www.math.emory.edu/~dwight/papers/21-DD-ALGOS2020.pdf#page=2) [2] considers a quotient of $B(2^n)$ by a subgroup of $S_{2^n}$ or an age of a hereditary equivalence, noting neither appears available in general. The 2020 slides [3], [heading “Is $FD(n)$ a quotient or age?”](https://algos2020.loria.fr/wp-content/uploads/2020/08/plenary-26-17h-Dwight.pdf#page=54), credit Maurice Pouzet (indexed source).

Write $[E]^{<\omega}$ for the finite subsets of an arbitrary set $E$. Following the finite-set frequency formulation of Pouzet and Rosenberg [4], p. 349, we call an equivalence $\sim$ on this family *hereditary* if $S\sim T$ implies both $|S|=|T|$ and, for every equivalence class $C$,

$$
  \#\{U\subseteq S:U\in C\}=\#\{V\subseteq T:V\in C\}.
$$

The age has these classes as elements, with $[S]\le[T]$ when some representative of the first is contained in some representative of the second. No separate Sperner, rank-symmetry or symmetric-chain result is claimed.

**Theorem.** For $n\ge0$, the following are equivalent:

1. $FD(n)$ is order-isomorphic to the orbit quotient of a finite Boolean lattice by a subgroup of ground-set permutations.
2. $FD(n)$ is order-isomorphic to the age of a hereditary equivalence on $[E]^{<\omega}$, for some ground set $E$.
3. $n\le2$.

Moreover, every realizing ground set in (2) has exactly $2^n$ elements; in (1) the Boolean lattice must be $B(2^n)$.

**Proof.**

Heredity implies the equivalent, stronger representative formulation

$$
  [S]\le[T]\quad\Longleftrightarrow\quad
  \exists U\subseteq T:\ U\sim S. \tag{1}
$$

Indeed if $U\subseteq V\sim T$, the class of $U$ occurs with positive frequency in $V$, and hence in $T$. This proves transitivity of the age order, and cardinality preservation proves antisymmetry: if both comparisons hold, a representative in (1) must have the same size as $T$ and equal $T$. Thus the age is a poset. A subgroup of permutations $G\le\operatorname{Sym}(E)$ induces a hereditary orbit equivalence: each group permutation is a bijection on subsets preserving orbit labels, and therefore preserves all frequencies.

### Ranks and triangle types

Assume (2), and write $f(S)\in FD(n)$ for the ideal corresponding to the class of $S$. It is surjective, has fibers of equal representative cardinality, and obeys (1). We first show

$$
                       |f(S)|=|S|.\tag{2}
$$

Strict containment of finite subsets gives strict increase of their classes, because their cardinalities differ, so a chain obtained by inserting the elements of $S$ gives $|f(S)|\ge|S|$. Conversely, a nonempty downset $I=f(S)$ has a maximal element $X$ (choose an element of greatest cardinality). Removing $X$ leaves a downset $J\subsetneq I$ of size $|I|-1$: a remaining element $Y$ cannot contain $X$ strictly. By (1) there is a proper subset $T\subsetneq S$ with $f(T)=J$. Induction on $|I|$, starting with the empty ideal, yields $|I|=|J|+1\le |T|+1\le|S|$. This proves (2). In particular all representatives have size at most $2^n$. A representative $S_*$ of the full ideal $B(n)$ has size $2^n$, and no point can lie outside it, since inserting such a point would violate that bound. Therefore $E=S_*$ is finite with the asserted size.

For $A\subseteq[n]$ put

$$
                        F_A=\{\varnothing\}\cup\{\{i\}:i\in A\}.
$$

It is a downset of size $1+|A|$, and $F_A\subseteq F_B$ exactly when $A\subseteq B$. Every nonempty ideal of size at most three is of this form: if it contained a subset of cardinality at least two, it would already contain at least four subsets of that element. Thus each pair of distinct ground-set points $x,y$ has a unique color $i$ given by $f(\{x,y\})=F_{\{i\}}$. Denote it $c_0(x,y)$.

For three distinct points $x,y,z$, (2) gives $f(\{x,y,z\})=F_{\{i,j\}}$ for distinct $i,j$. The pair colors present in that triangle are exactly $\{i,j\}$. To see this, a color occurs precisely when its rank-two ideal is below the rank-three ideal, by (1). In particular there are no monochromatic or rainbow triangles. Each two-color type occurs by surjectivity of $f$. The repeated color is fixed for the type, since two representatives of the same ideal have the same number of two-element subsets of each color. Define $i\succ j$ for distinct $i,j$ if color $i$ repeats in type $\{i,j\}$. This is an orientation of every unordered pair of colors.

### The tournament has no cycle

Suppose $i\succ j\succ k\succ i$. The distinct colors give the size-four ideal $F_{\{i,j,k\}}$, with four-element representative $S$ by (2). Using (1), choose three-element subsets $U,V\subseteq S$ of respective types $\{i,j\}$ and $\{j,k\}$. Since their classes differ, $U\ne V$; being distinct three-subsets of a four-set, they have exactly two common points $u,v$. Write $U=\{x,u,v\}$ and $V=\{y,u,v\}$, so the four points are distinct.

The common edge $uv$ must have color $j$. In $U$, color $i$ repeats; both $xu,xv$ consequently have color $i$. In $V$, color $j$ repeats, and after swapping $u,v$ if necessary, $yu$ has color $j$ and $yv$ has color $k$. The triangle $x,y,u$ contains colors $i,j$, so its third edge $xy$ must be of color $i$. The triangle $x,y,v$ contains colors $i,k$, so its third edge must instead be of color $k$. This is impossible.

An orientation of every distinct pair with no directed three-cycle is a strict total ordering. Indeed, if $i\succ j\succ k$, the opposite comparison $k\succ i$ would form such a cycle. Give each color $i$ the integer label $1+\#\{j:i\succ j\}$. These labels lie in $[1,n]$, and $i\succ j$ implies the label of $i$ is larger: all colors below $j$ are below $i$, and $j$ itself is also below $i$. They are therefore distinct. Since there are $n$ colors the labels are precisely $1,\ldots,n$. Let $c(x,y)$ be the label of the edge color and set $c(x,x)=0$. In each triangle on distinct points the greatest label occurs twice and the remaining label is strictly smaller. In particular for all $x,y,z\in E$, including coincident points,

$$
               c(x,z)\le\max(c(x,y),c(y,z)).\tag{3}
$$

### Binary saturation and the four-point obstruction

Call a finite set $S$ of points *small at level $r$* if all of its pair labels are at most $r$. We show by induction that then $|S|\le2^r$. The level-zero claim holds because distinct points have positive labels. At level $r+1$, if $S\ne\varnothing$ choose $p\in S$, and split $S$ into

$$
 A=\{x\in S:c(p,x)\le r\},\qquad
 B=\{x\in S:c(p,x)>r\}.
$$

Equation (3) implies $A$ is small at level $r$. Every point $x\in B$ has $c(p,x)=r+1$, and two such points cannot also have mutual label $r+1$, since that would produce a monochromatic triangle. Thus $B$ is small at level $r$ as well. If $x\in A,y\in B$, applying (3) to $(p,x,y)$ gives $c(x,y)=r+1$. Induction gives $|S|=|A|+|B|\le2^{r+1}$.

When equality holds at a positive level, both $A,B$ must attain the bound $2^r$, and all their cross labels equal $r+1$. A further induction shows that a saturated level-$r$ set contains a pair of every positive label at most $r$: the label $r$ occurs across its two nonempty halves, and every smaller positive label occurs in either saturated half. The entire ground set $E$, of size $2^n$, attains the level-$n$ bound.

Suppose now that $n\ge3$. Take a pair $x,y$ of label $n-1$ in one saturated top half and a pair $u,v$ of label $n-2$ in the other. The four cross edges have label $n$, so the four points are distinct. Denote the original colors for these three labels by $i,j,k$, respectively. The ideal $I=f(\{x,y,u,v\})$ has size four by (2), and contains the three rank-two ideals $F_{\{i\}},F_{\{j\}},F_{\{k\}}$. Their union is $F_{\{i,j,k\}}$ of size four, hence $I=F_{\{i,j,k\}}$. Since it contains $F_{\{i,j\}}$, (1) requires a three-subset $T\subseteq\{x,y,u,v\}$ with $f(T)=F_{\{i,j\}}$. But every such $T$ meets both pairs and includes an edge of label $n$, whose color $k$ cannot occur in that ideal. This contradiction proves $n\le2$.

### The three positive cases

For $n=0$ the singleton ground set gives the two-element chain. For $n=1$ the full permutation group of a two-point ground set gives the three-element chain of sizes. Both are exactly the downset lattices of the corresponding Boolean lattices.

For $n=2$, partition $E=\{0,1,2,3\}$ into $\{0,1\},\{2,3\}$, and take the subgroup preserving the partition (allowing exchange of the two blocks). A subset is classified up to this group by its two occupancies, in increasing order $(a,b)$, $0\le a\le b\le2$: block swaps align occupancies and independent swaps within each block align subsets of equal sizes. An orbit is below another exactly when their sorted occupancies compare componentwise. Indeed the larger required occupancy must fit into some block capacity, hence into the larger capacity, and the smaller capacity must receive an occupancy at least as large as the smaller required one. Conversely the sorted matching realizes both inequalities by suitable subsets and block permutations. The six types have single classes at sizes $0,1,3,4$ and two incomparable classes of size two. They are exactly the six downsets of $B(2)$: the empty set, $\{\varnothing\}$, $F_{\{0\}}$, $F_{\{1\}}$, $F_{\{0,1\}}$, and $B(2)$. Here the within-block pair is sent to $F_{\{0\}}$ and the cross-block pair to $F_{\{1\}}$. This constructs actual orbit quotient order-isomorphisms from $B(2^n)$ in all three cases. Orbit equivalence is hereditary as proved above, giving (3) $\Rightarrow$ (1) $\Rightarrow$ (2), and the obstruction gives (2) $\Rightarrow$ (3). □

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/69b168b8ca3db2ffff45467a084b18226d8f7c6e/results/combinatorics-and-graph-theory/pouzet-duffus-free-distributive-quotient-age/lean) verifies both classifications and the exact ground size without external inputs (grade A). The kernel checks all 16 subsets and permutation witnesses in the four-point case. All 15 audited declarations use only standard Lean axioms.

## AI Usage

OpenAI Dot developed the rank, tournament and binary argument and formalized it.

## AI Reviewers

A separate OpenAI Dot review checked the proof and sources and replayed all 13 modules.

## Revision history

We made the quotient and permutation checks explicit. The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/combinatorics-and-graph-theory/pouzet-duffus-free-distributive-quotient-age/note.pdf) remains available.

## References
[1] Dwight Duffus. [Symmetry in Quotients of Partially Ordered Sets](https://math.colorado.edu/blast/2017/BLAST2017Abstracts.pdf). BLAST 2017 abstracts, pp. 18–19, 2017.

[2] Dwight Duffus. [Extremal Problems for Boolean Lattices and their Quotients](https://www.math.emory.edu/~dwight/papers/21-DD-ALGOS2020.pdf). ALGOS 2020 conference abstract, 2020.

[3] Dwight Duffus. [Extremal Problems for Boolean Lattices and their Quotients](https://algos2020.loria.fr/wp-content/uploads/2020/08/plenary-26-17h-Dwight.pdf). ALGOS 2020 plenary slides, 2020.

[4] Maurice Pouzet and Ivo G. Rosenberg. Sperner properties for groups and relations. *European Journal of Combinatorics*, 7(4):349–370, 1986.
[doi:10.1016/S0195-6698(86)80007-5](https://doi.org/10.1016/S0195-6698(86)80007-5)
