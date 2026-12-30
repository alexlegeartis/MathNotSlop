# A graph with no minimal optimal sum labeling (1998)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

We give a connected seven-vertex graph of sum number one for which no optimal sum labeling uses the label 1. This answers a question posed by Miller, Ryan and Smyth in 1998 in the ordinary setting of finite simple graphs and injective positive-integer labels. The counterexample is the underlying loopless graph of a member of the gap family studied by Konečný et al. An exact finite certificate examines vertex orders and ranks of sum witnesses, rather than bounding the integer labels.

## Original question

For a finite simple graph, a *sum labeling* is an injective assignment of positive integers to its vertices such that distinct vertices are adjacent exactly when the sum of their labels is another vertex label. The *sum number* $\sigma(H)$ of a graph $H$ is the least number of additional isolated vertices needed for such a labeling. A sum labeling of $H$ together with $\sigma(H)$ isolates is *optimal*. [Miller, Ryan and Smyth (1998)](https://www.cas.mcmaster.ca/~bill/cocktail.ps), Section 1, item (5), call an optimal labeling *minimal* when it contains the least label $1$, and ask:

> It is not known whether or not every graph $G$ has at least one minimal labelling.

The question concerns the ordinary injective, positive-integer, loopless setting.

**Theorem.** There is a connected seven-vertex graph $H$ with $\sigma(H)=1$ such that no sum labeling of $H\cup K_1$ uses the label $1$.

## The counterexample

Take $H$ on seven vertices named $2,3,4,5,6,7,8$ with edge set

$$
 \{23,24,25,26,28,34,35,37,46\},
$$

where $ij$ denotes the unordered pair $\{i,j\}$. Every vertex is adjacent to $2$ or $3$, and these two are adjacent, so $H$ is connected. Let $G$ be $H$ together with an isolated vertex named $10$. The set of labels

$$
 S=\{2,3,4,5,6,7,8,10\}
$$

gives exactly the nine specified edges, with sums respectively $5,6,7,8,10,7,8,10,10$. Indeed, inspection of the unordered pairs of distinct integers in $S$ whose sum is at most $10$ shows that these are all pairs with sum in $S$. Pairs involving $10$ have sum larger than the maximum. Thus the labels given by the vertex names are a sum labeling of $G$. On the other hand, the vertex bearing the largest label in any sum graph is isolated, since every label is positive. As $H$ has no isolated vertex, it follows that $\sigma(H)=1$.

It remains to show that $G$ admits no sum labeling using $1$.

## Necessary rank conditions

Suppose a sum labeling of $G$ has increasing labels

$$
 1=x_1<x_2<\cdots<x_8
$$

on an ordered list of vertices $v_1,\dots,v_8$. Since vertex $10$ is the only isolate of $G$, it must be $v_8$. The other names can occur in any order subject to the necessary degree bound

$$
 \deg(v_i)\le 8-i\qquad (1\le i\le8). \tag{1}
$$

In fact the sums of $x_i$ with the distinct labels of its neighbors must be distinct labels larger than $x_i$. The degrees in the fixed name order $2,3,4,5,6,7,8,10$ are $5,4,3,2,2,1,1,0$. The usual degree-order obstruction for sum graphs originates with [Hao (1989)](https://combinatorialpress.com/jcmcc-articles/volume-006/on-sum-graphs/); see also [Smyth (1992), Lemma 3.2](https://korandi.org/docs/misc/setsgraphsnumbers/setsgraphsnumbers46.pdf#page=7).

For each edge write its endpoint ranks $(a,b)$ with $a<b$, and let $c(a,b)$ be the rank of the unique sum label $x_a+x_b$. The following three conditions are necessary:

1. $b<c(a,b)\le 8$, since both labels are positive.
2. If distinct edge pairs $(a,b)$ and $(r,s)$ satisfy $a\le r$ and $b\le s$, then $c(a,b)<c(r,s)$. At least one inequality is strict, and consequently $x_a+x_b<x_r+x_s$.
3. If $a=1$, then $c(a,b)=b+1$. Indeed the sum is $1+x_b$, and no integer can lie strictly between it and $x_b$.

Each putative labeling therefore yields an allowed vertex order and an assignment of nine witness ranks satisfying these three conditions. Its labels solve the following ten rational linear equations:

$$
 x_1=1,\qquad x_a+x_b-x_{c(a,b)}=0
 \quad\text{for all nine edges }(a,b). \tag{2}
$$

We enumerate these discrete choices exactly, retaining all possibilities from the necessary conditions.

## Exact certificate

The recursion below lists all vertex orders allowed by (1) and all their assignments of witness ranks. Within any fixed order the nine edge pairs are sorted in increasing lexicographic order, first by the smaller endpoint rank, then by the larger. If two distinct edge pairs are componentwise comparable, the smaller one occurs earlier in this order; hence at the later step its lower bound is imposed. No condition from the preceding list is lost. At each complete assignment form the augmented matrix for (2): its first row is $(1,0,\dots,0\mid1)$ and the row for edge $(a,b)$ with witness $c$ is $(e_a+e_b-e_c\mid0)$, where $e_i$ denotes the $i$th coordinate row of $\mathbb Q^8$.

The table will use $I$ for inconsistent systems, $F$ for consistent systems of rank below eight, $Q$ for unique nonintegral solutions, $N$ for unique integral solutions that are not strictly increasing, and $R$ for unique strictly increasing integral solutions. The following recurrence and elimination use only bounded integer enumeration and exact rational arithmetic.

```text
Initialize all counts to zero, grouped by the name v[1].
For each permutation v[1..7] of (2,3,4,5,6,7,8):
    v[8] = 10
    if some deg(v[i]) > 8-i: continue
    count O; previous = A for this name v[1]
    e[1..9] = endpoint-rank pairs (a[j],b[j]), a[j]<b[j],
              sorted in increasing lexicographic order
    Visit(1, empty list)
    if A > previous: count S (for this name v[1])

Visit(j, c[1..j-1]):
    if j=10:
        count A
        form the 10-by-9 augmented matrix (see text)
        solve over Q by the elimination below
        if inconsistent: count I
        else if rank < 8: count F
        else if some x[i] is nonintegral: count Q
        else if some x[i] >= x[i+1]: count N
        else: count R and record x
        return
    L = max({b[j]+1} union
            {c[i]+1: i<j, a[i]<=a[j], b[i]<=b[j]})
    U = b[j]+1 if a[j]=1, otherwise 8
    for each integer c[j] from L to U:
        Visit(j+1,c[1..j])
```

Maintain a dictionary $B$ of pivot rows, initially empty. For each of the ten augmented rows $r$, in the given order, do the following. For each existing pivot $k$ in increasing order, replace $r$ by $r-r_kB[k]$. If the first eight entries of $r$ vanish, the system is inconsistent precisely when its ninth entry is nonzero; otherwise discard this zero row. If some entry among the first eight is nonzero, let $k$ be the first such position and insert $B[k]=r/r_k$. Each pivot row has pivot 1 and zeros before the pivot. In the consistent case the rank is $|B|$. When the rank is eight, recover the unique solution by backward substitution:
$$
 x_k=B[k]_9-\sum_{j>k}B[k]_jx_j,\qquad k=8,\dots,1.
$$
Every initial entry is $-1,0$ or $1$; all operations are rational. No upper bound on the numerical labels is imposed.

The first table counts admissible vertex orders (O), orders with at least one complete assignment (S), and complete assignments (A), grouped by the *name* of the vertex having least label. In particular there are no rank-deficient systems.

| $v_1$ | O | S | A | I | F | Q | N | R |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|2|108|67|152|113|0|0|8|31|
|3|72|32|51|28|0|0|3|20|
|4|48|10|11|8|0|0|0|3|
|5|32|5|6|4|0|0|1|1|
|6|32|0|0|0|0|0|0|0|
|7|16|0|0|0|0|0|0|0|
|8|16|4|4|3|0|0|1|0|
|Total|324|118|224|156|0|0|13|55|

The second table contains all distinct increasing integer vectors, their multiplicities among the 55 surviving assignments, and their number of edges

$$
 E(x)=\sum_{1\le i<j\le8}
 \mathbf{1}_{\{x_i+x_j\in\{x_1,\dots,x_8\}\}}.
$$

| Increasing label vector | Multiplicity | $E(x)$ |
|:---|---:|---:|
| $(1,2,3,4,5,6,7,8)$ | 18 | 12 |
| $(1,2,3,4,5,6,7,9)$ | 12 | 12 |
| $(1,2,3,4,5,6,7,10)$ | 2 | 11 |
| $(1,2,3,4,5,6,7,11)$ | 1 | 11 |
| $(1,2,3,4,5,6,8,9)$ | 4 | 11 |
| $(1,2,3,4,5,6,8,10)$ | 1 | 10 |
| $(1,2,3,4,5,6,9,10)$ | 1 | 10 |
| $(1,2,3,4,5,7,8,9)$ | 2 | 11 |
| $(1,2,3,4,5,7,8,10)$ | 2 | 10 |
| $(1,2,3,4,5,7,8,11)$ | 1 | 10 |
| $(1,2,3,4,6,7,8,9)$ | 1 | 10 |
| $(1,2,3,5,6,7,8,9)$ | 4 | 11 |
| $(1,2,3,5,6,7,8,10)$ | 1 | 10 |
| $(1,2,3,5,7,8,9,10)$ | 1 | 10 |
| $(1,3,4,5,6,7,8,11)$ | 2 | 10 |
| $(1,3,4,5,6,7,9,10)$ | 1 | 10 |
| $(1,3,4,5,6,7,10,11)$ | 1 | 10 |

This count depends only on the numerical vector, not on the assignment of names to its entries. Every vector has at least ten edges, whereas $G$ has exactly nine. Hence none can be a sum labeling of $G$. This eliminates every allowed assignment from (2) and proves the theorem. $\square$

## Related work

[Konečný, Kučera, Novotná, Pekárek, Šimsa and Töpfer (2017)](https://arxiv.org/abs/1708.00552v1), [journal version (2018)](https://doi.org/10.1016/j.jda.2018.11.003), study the same question. They prove negative results for relaxed notions of sum labeling, namely graphs with loops and noninjective labelings (Theorems 1 and 2), leaving the simple injective case of the original question unresolved. Their gap family $A_n$ arises from the set $\{2,3,\dots,n,n+2\}$ with loops allowed; the graph $G$ used here is precisely the underlying loopless graph of $A_8$. We do not claim the gap family itself as new, and their obstruction in the presence of loops does not by itself establish the obstruction after the loops are removed. The exact certificate above establishes the obstruction in the ordinary simple injective setting.

[Fernau and Gajjar (2021), p. 13](https://arxiv.org/pdf/2107.12973v1#page=13), explicitly restate the original question as open in 2021, and its [journal version (2023), Section 5](https://doi.org/10.1007/s00224-023-10130-2) does so again in 2023. Their construction with first label 1 concerns space complexity and need not use the optimal number of isolates. Their [later work (2024)](https://doi.org/10.1016/j.disc.2024.113893) characterizes sum numbers for graphs of maximum degree two and discusses the distinct disjoint-union question. [Li (2022)](https://arxiv.org/abs/2107.09025v2) studies label-span parameters (spum and sum-diameter); the present result is not about minimizing label span. We make no claim that the counterexample has the least possible order, nor do we settle the general disjoint-union conjecture or the general gap-family conjectures.

## AI Usage

OpenAI Dot developed the counterexample and exact finite certificate, checked the arithmetic, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the mathematical proof, the precise source question and the related literature, and reproduced the complete certificate using a separate exact rational elimination and enumeration of witness ranks. No formalization or human review is claimed.

[Bibliography](refs.bib)
