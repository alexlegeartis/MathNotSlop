# Counting designated minimum dominating pairs in permutation graphs (2018)

A recurrence counts permutations whose labeled inversion graph has domination number two and whose specified pair dominates. It combines the previously known unrestricted pair count with the least-universal-vertex decomposition. All counts through order N can be evaluated in O(N^4) arithmetic operations.

## Question and conventions
Open Problem 9.4, page 18 of the 2018 preprint [@baren2018], asks for the number of permutation graphs with domination number two dominated by a fixed pair. The journal version appeared in 2021 [@baren2021]. We use the source's labeled convention: for a permutation $\pi$ of $[n]=\{1,\ldots,n\}$, labels $i<j$ are adjacent if and only if $i$ occurs after $j$ in $\pi$. The graph determines the permutation, since adjacency determines the relative order of every pair. A set dominates if every vertex outside it is adjacent to a member. A universal vertex is adjacent to every other vertex.

The source already counts permutations dominated by any fixed pair (Theorems 3.2 and 3.4, Corollary 3.5) and supplies the universal-vertex criterion and least-universal decomposition (Lemma 2.3, Lemma 2.5 and Theorem 2.6). Our contribution is their combination into a marked recurrence excluding all universal vertices.

## Counting formulas
For $1\le u<v\le n$, let $A_n(u,v)$ count permutations dominated by $\{u,v\}$ and $B_n(u,v)$ count those having domination number exactly two and dominated by that pair. Let $U_m$ count permutations of $[m]$ without a universal vertex, with $U_0=1$. Put $a=u-1$, $b=v-u-1$, $c=n-v$. A compact expression for the already known unrestricted pair count is
$$
A_n(u,v)=a!b!c![x^ay^bz^c]\frac{1}{(1-y-z)(1-x-y)}
\left(\frac1{1-x-z}+\frac1{1-x-y-z}\right).
$$
The other auxiliary count satisfies the source recursion
$$
U_m=m!-\sum_{w=1}^m U_{w-1}(m-w)!.
$$
The requested count satisfies
$$
\begin{aligned}
B_n(u,v)=A_n(u,v)
&-\sum_{w=1}^{u-1}U_{w-1}A_{n-w}(u-w,v-w)\\
&-\sum_{w=u}^{v}U_{w-1}(n-w)!\\
&-\sum_{w=v+1}^{n}B_{w-1}(u,v)(n-w)!.
\end{aligned}
$$
Empty sums vanish. The recurrence determines every $B_n(u,v)$ in increasing order of $n$.

## Proof
First consider the two possible orders of $u,v$ in the permutation and the three gaps before, between and after them. Partition the other labels into groups $X,Y,Z$ of sizes $a,b,c$, respectively smaller than $u$, between $u,v$, and larger than $v$. A label must invert with at least one of $u,v$. If $u$ precedes $v$, the three gaps accept respectively $Y,Z$; $X,Z$; and $X,Y$. If $v$ precedes $u$, only the middle gap changes, accepting all three groups. For fixed counts of the groups in the gaps, selecting the labels and ordering each gap gives a product of multinomial coefficients and gap-length factorials. Dividing by $a!b!c!$, the series for a gap accepting certain groups is the geometric series in the sum of their variables. Multiplication over the gaps and addition over the two orders give the displayed expression for $A_n(u,v)$.

A universal label $w$ forces all larger labels to precede it and all smaller labels to follow it. Conversely this arrangement makes $w$ universal. The graph is the complete join of the two interval blocks and $w$: every edge between different blocks is present. A label smaller than $w$ is universal in the whole graph exactly when it is universal within the smaller block. Thus $w$ is the least universal label if and only if the smaller block has no universal vertex. Counting the two blocks proves the formula for $U_m$.

To obtain $B_n(u,v)$ from $A_n(u,v)$, remove precisely the permutations having a universal vertex. Partition them by their least universal label $w$.

- If $w<u$, both distinguished labels are in the larger block. Their pair dominates the full graph precisely when it dominates that block. The smaller block has $U_{w-1}$ possibilities; shifting the larger labels gives $A_{n-w}(u-w,v-w)$ possibilities.
- If $u\le w\le v$, the pair contains $w$ or straddles the two blocks. In either event it dominates automatically. There are $U_{w-1}(n-w)!$ choices.
- If $w>v$, both labels lie in the smaller block. They must dominate that block, which has no universal label. Hence it has domination number exactly two, with $B_{w-1}(u,v)$ possibilities. The larger block contributes $(n-w)!$.

These classes are disjoint and exhaustive. Their subtraction gives the claimed recurrence.

## Convolution inversion and evaluation
In gap coordinates, write $A(a,b,c)=A_{a+b+c+2}(a+1,a+b+2)$ and define $B(a,b,c)$ analogously. Put
$$
T(a,b,c)=A(a,b,c)-\sum_{i=0}^{a-1}U_i A(a-1-i,b,c)
-\sum_{i=a}^{a+b+1} U_i(a+b+c+1-i)!.
$$
The recurrence is $B(a,b,c)+\sum_{j=0}^{c-1}B(a,b,j)(c-1-j)!=T(a,b,c)$. With formal series $F(t)=\sum_{m\ge0}m!t^m$ and $U(t)=\sum_{m\ge0}U_mt^m$, the auxiliary recurrence gives $U(t)(1+tF(t))=F(t)$. Hence $(1+tF(t))^{-1}=1-tU(t)$, yielding
$$
B(a,b,c)=T(a,b,c)-\sum_{j=0}^{c-1}U_{c-1-j}T(a,b,j).
$$
No convergence assumption is required.

All coefficients of the rational expression through total degree $N-2$ take $O(N^3)$ arithmetic operations: multiplication by $1/(1-\sum x_i)$ updates each coefficient as the old coefficient plus the already computed new coefficients with one listed index decremented. Negative indices contribute zero. Each of the $O(N^3)$ marked counts then uses $O(N)$ terms. The total is $O(N^4)$ arithmetic operations and $O(N^3)$ integer storage; counts and intermediate nonnegative summands have $O(N\log N)$ bits. This is not a bit-operation bound.

For illustration, the triples $(U_n,\sum_{u<v}B_n(u,v),B_n(1,n))$ for $n=2,\ldots,8$ are
$$
\begin{array}{c|rrr}
n&U_n&\sum B_n&B_n(1,n)\\\hline
2&1&1&1\\3&3&4&2\\4&14&28&8\\5&77&200&41\\6&497&1591&257\\7&3676&13893&1876\\8&30677&132702&15557
\end{array}
$$
The middle column counts marked pairs, not distinct graphs. In particular this does not answer Open Problems 9.1--9.3.

## Related Work

The original authors established the unrestricted fixed-pair count and the least-universal-vertex splitting. The refinement here is the marked recurrence excluding universal vertices.

## AI Usage
OpenAI Dot developed the recurrence and checked the counts through order seven.

## AI Reviewers
An independent OpenAI Dot reviewer checked the source and proof and reconstructed every marked count through order eight. No human or Lean review is claimed.
