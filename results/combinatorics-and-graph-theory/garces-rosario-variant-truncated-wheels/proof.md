# The metric dimension conjecture for variant truncated wheels is false (2015)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Source question

A resolving set of a finite connected graph is a set of vertices whose shortest-path distance vectors distinguish all vertices. Its minimum cardinality is the metric dimension $\beta(G)$.

Garces and Rosario, *Computing the Metric Dimension of Truncated Wheels*, Applied Mathematical Sciences 9(56) (2015), 2761–2767, defined $TW_n^*$ in Section 3 (p. 2766). Their [Conjecture 3.1, p. 2767](https://www.m-hikari.com/ams/ams-2015/ams-53-56-2015/garcesAMS53-56-2015.pdf#page=7) claims $\beta(TW_n^*)=3$ for $n=3,6$, $2$ for $n=4,5$ and $\lceil n/2\rceil-1$ for every $n\ge7$.

Write the vertices as $a,b_1,\dots,b_n,\ell_1,r_1,\dots,\ell_n,r_n$, where $\ell_i=c_{i,1}$ and $r_i=c_{i,2}$ in the source notation. All indices are cyclic. The edges of $TW_n^*$ are exactly
$$
ab_i,\quad b_ib_{i+1},\quad b_i\ell_i,\quad b_ir_i,\quad\ell_ir_i,\quad r_i\ell_{i+1}
\quad(1\le i\le n).
$$
Omitting the inner-cycle edges $b_ib_{i+1}$ gives the ordinary graph $TW_n$, whose metric dimension was determined in the same paper.

## Theorem

For each integer $k\ge2$,
$$
\beta(TW_{5k}^*)\le2k.
$$
This disproves the conjectured equality for every $k\ge3$. Moreover $\beta(TW_{11}^*)\le4<5$.

## Exact distance layers

For $n\ge10$, the vertices at successive distances from $\ell_j$ are:
- Distance 0: $\ell_j$.
- Distance 1: $b_j,r_j,r_{j-1}$.
- Distance 2: $a,b_{j-1},b_{j+1},\ell_{j-1},\ell_{j+1}$.
- Distance 3: every remaining $b_i$, together with $r_{j-2},r_{j+1}$.
- Distance 4: all remaining outer vertices.

Each layer is obtained by taking the neighbors of the preceding layer and removing previously reached vertices. The hub ensures that all $b_i$ have distance at most three; adjacency to them ensures that all outer vertices have distance at most four. Thus
$$
\begin{aligned}
d(a,\ell_j)&=2,\\
d(b_i,\ell_j)&=\begin{cases}1&j=i,\\2&j=i\pm1,\\3&\text{otherwise},\end{cases}\\
d(\ell_i,\ell_j)&=\begin{cases}0&j=i,\\2&j=i\pm1,\\4&\text{otherwise},\end{cases}\\
d(r_i,\ell_j)&=\begin{cases}1&j=i,i+1,\\3&j=i-1,i+2,\\4&\text{otherwise}.\end{cases}
\end{aligned}
$$

## The periodic resolving set

Take $n=5k$, $k\ge2$, and choose $W=\{\ell_j:j\in J\}$, where $J$ consists of indices congruent to 1 or 3 modulo 5. The cyclic gaps between successive chosen indices alternate in length 2 and length 3. There are $2k\ge4$ distinct landmarks.

No $b_i$ or hub distance vector contains a 4. Every outer vertex has at least one coordinate equal to 4, because at most two coordinates differ from 4; any four consecutive indices contain at most two chosen indices. Every $b_i$ vector has an entry 3, whereas the hub vector is all 2.

For $i\in J$, the vector of $b_i$ has a unique 1 identifying $i$. If $i\notin J$, its coordinates equal to 2 are the chosen indices adjacent to $i$. If $i$ is the interior point of a length-2 gap, the two bounding indices determine the gap and hence $i$. If $i$ lies in a length-3 gap, the vector identifies a single neighboring chosen index and that index bounds exactly one length-3 gap; hence $i$ is uniquely determined again. The same argument, replacing the default distance 3 by 4 and selected-index distance 1 by 0, distinguishes all $\ell_i$.

The vectors of $\ell_i$ contain only even entries. Every $r_i$ has an odd entry, since the four consecutive indices $i-1,i,i+1,i+2$ contain a chosen index.

For $r_i$, if one of $i,i+1$ is chosen, the vector has exactly one entry 1 identifying the chosen index $j$. The only possibilities are $r_{j-1},r_j$. One is on the length-2 side of $j$, the other on the length-3 side. Only the former has an extra coordinate of value 3, at the opposite bounding index of the length-2 gap. If neither $i$ nor $i+1$ is chosen, these are the two interior indices of a length-3 gap. The two coordinates of value 3 identify its two bounding indices, which uniquely determine $r_i$. This distinguishes all outer vertices and completes the proof of the resolving-set claim.

For $k\ge3$ the difference between the conjectured dimension and this upper bound is
$$
\left\lceil\frac{5k}{2}\right\rceil-1-2k=\left\lceil\frac{k}{2}\right\rceil-1\ge1.
$$

## Four landmarks at $n=11$

In the order $(\ell_1,\ell_3,\ell_6,\ell_8)$ the hub vector is $2222$. The exact distance table is

| $i$ | $b_i$ | $\ell_i$ | $r_i$ |
|---:|:---:|:---:|:---:|
|1|1333|0444|1344|
|2|2233|2244|3144|
|3|3133|4044|4144|
|4|3233|4244|4334|
|5|3323|4424|4414|
|6|3313|4404|4413|
|7|3322|4422|4431|
|8|3331|4440|4441|
|9|3332|4442|4443|
|10|3333|4444|3444|
|11|2333|2444|1444|

All 34 vectors are distinct, proving the bound.

## Related results

Garces and Rosario's Lemma 2.3 already uses cyclic outer landmarks and distance-vector comparison for the ordinary truncated wheel. The additional inner-cycle edges lead to the alternating-gap construction here. Lazaro and Rosario, [The connected partition dimension of truncated wheels](https://doi.org/10.1080/09728600.2021.1966683), AKCE International Journal of Graphs and Combinatorics 18 (2021), 123–126, treated the connected partition dimension of $TW_n$ rather than the metric dimension of $TW_n^*$. The preceding proof refutes the original universal equality; it does not determine the entire replacement spectrum or the smallest counterexample.

**AI Usage:** OpenAI Dot developed the counterexamples, proved the periodic construction and drafted this note.

**AI Reviewers:** A separate OpenAI Dot researcher independently verified the original conjecture, exact distance layers, periodic resolving-set argument, four-landmark distance table and scoped prior work.
