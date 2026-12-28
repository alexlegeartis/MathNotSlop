# Exact 2-rainbow domination of the remaining lexicographic products (2012)

Alexey Kravatskiy, 28 December 2026  
Research led by OpenAI Dot

## Abstract

Kraner Šumenjak, Rall and Tepeh identified the only remaining case in their determination of 2-rainbow domination numbers of lexicographic products: the second factor has rainbow domination number three and admits a minimum labeling using both colors at one vertex. We give an exact formula solely in terms of two ordinary dominating sets of the first factor. On paths, an exact finite recurrence with additive period seven proves the authors' conjectured bound sharp for every nontrivial path.

## Original questions

All graphs are finite and simple. The *lexicographic product* $G\circ H$ has vertex set $V(G)\times V(H)$, with $(g,h)$ adjacent to $(g',h')$ if $gg'\in E(G)$ or if $g=g'$ and $hh'\in E(H)$. For a graph $X$, write $N_X(x)$ for the open neighborhood of $x$. A *dominating set* of $X$ is a set $D\subseteq V(X)$ such that each vertex outside $D$ has a neighbor in $D$.

A *2-rainbow dominating function* is a map

$$f:V(X)\longrightarrow \{\varnothing,\{1\},\{2\},\{1,2\}\}$$

such that $\bigcup_{y\in N_X(x)}f(y)=\{1,2\}$ whenever $f(x)=\varnothing$. Its weight is $\sum_{x\in V(X)}|f(x)|$; the minimum weight is denoted by $\gamma_{r2}(X)$.

Kraner Šumenjak, Rall and Tepeh, Section 4 [1, p. 13 of the first arXiv version], left open the following linked questions. Throughout, the relevant second factor $H$ satisfies

$$\gamma_{r2}(H)=3,\qquad
\text{some minimum labeling of }H\text{ uses }\{1,2\}.\tag{1}$$

Here and below, a labeling means a 2-rainbow dominating function whenever the domination condition is imposed.

Determine $\gamma_{r2}(G\circ H)$ under (1). In particular, is the upper bound in Proposition 3.9 for paths sharp? Writing $n=7q+r$, $0\le r\le6$, that bound for $P_n\circ H$ is

$$6q+r+\mathbf{1}_{\{1,2\}}(r),$$

where $P_n$ denotes the path on $n$ vertices.

The path construction in Proposition 3.9 assumes connected $H$ and begins with $n=2$. The trivial $n=1$ case has value $3$, not the displayed bound. We solve both substantive linked questions and allow disconnected second factors satisfying (1) as well.

## Exact formula in terms of the first factor

**Theorem 1.** For every graph $G$ and every graph $H$ satisfying (1),

$$\begin{aligned}
\gamma_{r2}(G\circ H)=\min_{A,B}\big(&|A|+|B|\\
&+|\{g\in A\setminus B:N_G(g)\cap A=\varnothing\}|\\
&+|\{g\in B\setminus A:N_G(g)\cap B=\varnothing\}|\\
&+|\{g\in A\cap B:N_G(g)\cap(A\cup B)=\varnothing\}|\big),
\end{aligned}\tag{2}$$

where the minimum is over all pairs of ordinary dominating sets of $G$. In particular the value does not depend on $H$ within the class (1).

### Proof of Theorem 1

A minimum labeling as in (1) consists of one vertex $u$ with a double label $\{1,2\}$, one distinct vertex $v$ with a singleton label, and empty labels elsewhere. Every vertex other than $u,v$ is adjacent to $u$, since only $u$ supplies one of the two colors. The graph $H$ has no universal vertex, since a single double label there would have weight two. Thus $u$ and $v$ are nonadjacent. The set $\{u,v\}$ dominates $H$, so the ordinary domination number of $H$ is exactly two. Also $|V(H)|\ge3$, as labeling every vertex of a graph on at most two vertices has weight at most two.

For $g\in V(G)$, refer to the copy on $\{g\}\times V(H)$ as the layer at $g$. For any product labeling let $U_g\subseteq\{1,2\}$ be the union of colors used in that layer. The colors supplied to every vertex of this layer by vertices in other layers form the set

$$T_g=\bigcup_{g'\in N_G(g)}U_{g'}.$$

Suppose $U_g=\{i\}$ but the other color is absent from $T_g$. Then every vertex in this layer must be labeled: any empty vertex would lack the other color. Its weight is $|V(H)|\ge3$. Replacing the whole layer by the above weight-three labeling of $H$ does not increase weight. It cannot harm neighboring layers because it only adds a color to their externally supplied sets. Repeating when necessary terminates after at most $|V(G)|$ replacements and shows that a minimum product labeling may be taken to satisfy

$$U_g=\{i\}\quad\Longrightarrow\quad
 \{1,2\}\setminus\{i\}\subseteq T_g.\tag{3}$$

We now determine the exact minimum possible weight of a single layer for prescribed union $U$ and external color set $T$, subject to (3). Encode the sets $\varnothing,\{1\},\{2\},\{1,2\}$ as $0,1,2,3$ respectively. In this order the costs $C[U,T]$ are

$$C=\begin{pmatrix}
 \infty&\infty&\infty&0\\
 \infty&\infty&2&1\\
 \infty&2&\infty&1\\
 3&2&2&2
 \end{pmatrix}.\tag{4}$$

An infinity entry means impossible or excluded by (3). To verify the finite entries:

- If $U=0$, all vertices are empty internally and both colors must be supplied externally. Thus only $T=3$ is possible and the cost is zero.
- If $U=\{i\}$, the other color is present in $T$ by (3). When $T=3$, one singleton label suffices, and at least one is necessary. When $T$ contains only the other color, all vertices bearing color $i$ inside the layer form a dominating set of $H$. This requires at least two vertices and is attained by labeling $u,v$ with $i$.
- If $U=3$, the weight is at least two. For $T=3$, one double label suffices. For $T=\{i\}$, give $u$ the opposite color and $v$ color $i$; every empty vertex is adjacent to $u$ and receives color $i$ externally. If $T=0$, the layer must be a 2-rainbow dominating function of $H$, of minimum weight three.

Every finite cost is attained with exactly the specified union $U$. Consequently the minimum of $\sum_g C[U_g,T_g]$ over all assignments of unions to layers is exact globally: choose in each layer its attaining labeling for the given pair $(U_g,T_g)$. Because each union is preserved, every layer receives precisely the external colors assumed, and the domination condition holds simultaneously. Conversely, every normalized minimum product labeling obeys these costs.

Put $A=\{g:1\in U_g\}$ and $B=\{g:2\in U_g\}$. By (4), each vertex outside $A$ must receive color one externally, so $A$ is a dominating set of $G$. Likewise $B$ is a dominating set. Conversely, any pair of dominating sets produces a finite entry of (4) at every layer. The cost at $g$ is $|U_g|$ except for three cases:

- $g\in A\setminus B$ with $N_G(g)\cap A=\varnothing$;
- $g\in B\setminus A$ with $N_G(g)\cap B=\varnothing$;
- $g\in A\cap B$ with $N_G(g)\cap(A\cup B)=\varnothing$.

In each of these cases the cost exceeds $|U_g|$ by one. Summing base costs gives $|A|+|B|$, proving (2).

The formula requires an optimization on $G$ alone, rather than a labeling of the product. It does not assert a polynomial-time algorithm for unrestricted $G$.

## Sharp path formula

**Theorem 2.** If $H$ satisfies (1), then for every $n\ge2$,

$$\gamma_{r2}(P_n\circ H)=6q+r+\mathbf{1}_{\{1,2\}}(r),\qquad
n=7q+r,\quad 0\le r\le6.$$

For $n=1$ the value is three.

### Proof of Theorem 2

Use the four color-set states and cost matrix in (4). For states $a,b$, write $a\vee b$ for the state encoding the union of their color sets. The path layers are indexed by $1,\ldots,n$; set the fictitious boundary states $U_0=U_{n+1}=0$. The total cost of the sequence of states is exactly

$$\sum_{i=1}^{n} C[U_i,U_{i-1}\vee U_{i+1}].$$

Define $D_j(a,b)$ as the least cost of the first $j-1$ layers when $U_{j-1}=a$, $U_j=b$, $U_0=0$, minimizing over earlier states. Initially $D_1(0,b)=0$ for each $b$ and $D_1(a,b)=\infty$ for $a\ne0$. The newest layer's cost is charged when its right neighbor is chosen, giving the recurrence

$$D_{j+1}(b,c)=\min_{a=0,1,2,3}\bigl(D_j(a,b)+C[b,a\vee c]\bigr).\tag{5}$$

The optimal cost for a path on $j$ vertices follows by finalizing its endpoint:

$$F_j=\min_{a,b\in\{0,1,2,3\}}(D_j(a,b)+C[b,a]).\tag{6}$$

Thus $F_j=\gamma_{r2}(P_j\circ H)$ exactly. The following table records the necessary entries of $D_j$. Each quadruple is one row of $D_j$, with column order $0,1,2,3$.

| $j$ | $a=0$ | $a=1$ | $a=2$ | $a=3$ | $F_j$ |
|---:|---|---|---|---|---:|
|1|(0,0,0,0)|(∞,∞,∞,∞)|(∞,∞,∞,∞)|(∞,∞,∞,∞)|3|
|2|(∞,∞,∞,0)|(∞,∞,2,1)|(∞,2,∞,1)|(3,2,2,2)|3|
|3|(3,3,3,3)|(3,3,3,3)|(3,3,3,3)|(3,2,2,2)|3|
|4|(3,3,3,3)|(3,3,3,3)|(3,3,3,3)|(4,4,4,4)|4|
|5|(4,3,3,3)|(5,4,4,4)|(5,4,4,4)|(5,5,5,5)|5|
|6|(5,5,5,4)|(6,5,5,4)|(6,5,5,4)|(6,5,5,5)|6|
|7|(6,6,6,5)|(6,6,6,6)|(6,6,6,6)|(6,6,6,6)|6|
|8|(6,6,6,6)|(7,7,7,7)|(7,7,7,7)|(8,7,7,7)|8|
|9|(8,7,7,6)|(8,8,8,7)|(8,8,8,7)|(9,8,8,8)|9|
|10|(9,8,8,8)|(9,9,9,8)|(9,9,9,8)|(9,8,8,8)|9|
|11|(9,9,9,9)|(9,9,9,9)|(9,9,9,9)|(10,10,10,10)|10|

All entries follow by taking the minima of four sums in (5); for example $D_2=C$, since only $a=0$ is allowed in $D_1$. The last column follows from (6). Notably,

$$D_{11}=D_4+6$$

entrywise. The recurrence (5) commutes with addition of the same constant to every entry. Hence induction yields $D_{j+7}=D_j+6$ for every $j\ge4$, and (6) likewise gives

$$F_{j+7}=F_j+6\qquad(j\ge4).$$

The values at $j=4,\ldots,10$ represent all residues modulo seven and agree with the desired formula. The two remaining cases $j=2,3$ are given by the table; $F_1=3$ also follows from $P_1\circ H=H$. This proves the claimed all-order formula, including sharpness of the source's bound.

## Related Work

The source's Lemma 3.1 [1] shows, for connected graphs, that the sets of layers carrying either color are ordinary dominating sets of the first factor. Its Proposition 3.9 supplies the path upper bound. The additional steps here are the exact four-state cost matrix in the exceptional second-factor class, yielding the complete formula in Theorem 1, and the additive period identity proving sharpness in Theorem 2.

Brezovnik and Kraner Šumenjak [2] study the distinct rainbow independent domination parameter. Cabrera-Martínez, Montejano and Rodríguez-Velázquez [3] reduce several scalar domination parameters of lexicographic products to weighted domination on the first factor. Neither provides the formula for the present two-color case. No earlier exact closure of the linked questions was found in the accessible subsequent research examined. This is a scoped literature check, not a guarantee of absolute priority; some later survey material was not available in full text.

## AI Usage

OpenAI Dot led the mathematical derivation, verified the primary source and prepared the exposition.

## AI Reviewers

A different OpenAI Dot researcher independently audited the exact layer costs, the finite recurrence and period identity, the original question and the subsequent literature and priority scope. The audit confirmed the mathematical result and scoped source check. This does not constitute a human peer review or formal verification.

## References

1. Tadeja Kraner Šumenjak, Douglas F. Rall and Aleksandra Tepeh. *Rainbow domination in the lexicographic product of graphs*. Discrete Applied Mathematics 161(13–14), 2133–2141, 2013. [DOI](https://doi.org/10.1016/j.dam.2013.03.011), [first arXiv version, 1 October 2012, Section 4](https://arxiv.org/pdf/1210.0514v1#page=13), [revised version, 13 March 2013](https://arxiv.org/pdf/1210.0514v2#page=14).
2. Simon Brezovnik and Tadeja Kraner Šumenjak. *Complexity of k-rainbow independent domination and some results on the lexicographic product of graphs*. Applied Mathematics and Computation 349, 214–220, 2019. [DOI](https://doi.org/10.1016/j.amc.2018.12.009).
3. Abel Cabrera-Martínez, Luis Pedro Montejano and Juan Alberto Rodríguez-Velázquez. *From w-Domination in Graphs to Domination Parameters in Lexicographic Product Graphs*. Bulletin of the Malaysian Mathematical Sciences Society 46, Article 109, 2023. [DOI](https://doi.org/10.1007/s40840-023-01502-5), [full text](https://d-nb.info/1301495808/34).
