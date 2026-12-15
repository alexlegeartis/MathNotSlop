# Pebbling Cartesian Powers of the Pentagon

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

[PDF](note.pdf) · [LaTeX](note.tex)

**Abstract.** We prove that the pebbling number of the Cartesian product of $d$ copies of the five-cycle is $5^d$, answering Question 5 of Chung (1989). We establish the odd two-pebbling property in every dimension. The key step is to reserve a solution in one layer while retaining enough disjoint pairs to send to another. A second induction handles the remaining case, in which all pairs lie at one vertex. Its two-dimensional base case has a finite certificate of 396 move sequences.

## 1. The question and the induction

A pebbling move removes two pebbles from one vertex and puts one pebble at a neighbor. The pebbling number $\pi(G)$ is the smallest $n$ such that every distribution of $n$ pebbles can put a pebble on any prescribed vertex. Write $X_d=C_5^{\square d}$, with coordinates in $\mathbb Z/5\mathbb Z$. A step adds $1$ or $-1$ in a single coordinate.

**Theorem 1 (Chung's Question 5).** For every $d\ge 1$,

$$
\pi(X_d)=5^d.
$$

Moreover, if a configuration has $n$ pebbles and $q$ vertices bearing an odd number of pebbles, then $n+q>2\cdot 5^d$ suffices to put two pebbles on any prescribed vertex.

The first assertion is Question 5 in [[C]](https://doi.org/10.1137/0402041), distinct from the general product inequality in Question 3. The lower bound follows by placing one pebble at every vertex except the target. A graph attaining this lower bound is called Class 0. The second assertion is its odd two-pebbling property.

Herscovici and Higgins [[HH]](https://doi.org/10.1016/S0012-365X(97)00229-X) proved the first assertion for the square, and Herscovici [[M]](https://doi.org/10.1016/j.disc.2007.12.045) proved the usual two-pebbling property for the square. The latter uses the number of occupied vertices in place of $q$, so it implies the odd version. Both properties hold for the five-cycle itself [[HH]](https://doi.org/10.1016/S0012-365X(97)00229-X). The induction uses Herscovici's product theorem [[H]](https://doi.org/10.1016/j.disc.2025.114943):

$$
\pi(C_5\square G)\le 5\pi(G)
\quad\text{if }G\text{ has the odd two-pebbling property.}
$$

For $d\ge3$, first apply this theorem to $X_{d-1}$, proving that $X_d$ is Class 0. In particular $\pi(X_3)=125$. Then prove odd two-pebbling for $X_d$ using only the lower-dimensional assertions and a separate one-pile lemma for $X_{d-1}$.

## 2. Reserving a solution

For a configuration $D$, put

$$
 b(D)=\sum_v\left\lfloor D(v)/2\right\rfloor,\qquad
 a(D)=\sum_v\left\lceil D(v)/2\right\rceil .
$$

Thus $b(D)$ counts disjoint pairs, $a(D)+b(D)=|D|$ and $2a(D)=|D|+q$. On a graph with $p$ vertices, $a(D)-b(D)=q\le p$. We say that a configuration solves a vertex if it can put one pebble there, possibly with no moves.

**Lemma 2 (Reservation).** Suppose $C\le D$ pointwise and $C$ solves $r$. There is a subconfiguration $E\le D$ solving $r$ such that

$$
 b(D-E)\ge b(D)-\max\{1,b(C)\}.
$$

If $D(r)$ is odd, one may replace the maximum by $b(C)$.

**Proof.** Trace the ancestry of a pebble at $r$ as a binary tree. The leaves are distinct original pebbles; the two children of every internal node lie at the same vertex and produce a pebble at a neighbor. Conversely, a tree with available leaves can be executed from the leaves up.

Among trees producing a pebble at $r$ with leaf multiplicities $E\le D$ and $b(E)\le b(C)$, choose one with the fewest leaves. A solution in $C$ guarantees existence. For a one-leaf tree the claim follows by removing a pebble from $D(r)$.

Otherwise, suppose some $E(v)$ is odd and $D(v)$ even. Two sibling leaves at $v$ contribute an even number, so some leaf at $v$ has an internal sibling. Replace the sibling's entire subtree by a spare original pebble at $v$, available since $D(v)>E(v)$. The removed subtree contains a pair of sibling leaves, so removing it decreases $b(E)$ by at least one. Adding a leaf increases $b(E)$ by at most one. This contradicts minimality. Therefore every odd $E(v)$ lies in an odd $D(v)$, and $b(D-E)=b(D)-b(E)$. ∎

The pairs in $D-E$ may be sent to another layer before the reserved solution is executed. This distinction is important when the solution consists of an original pebble already at the target.

## 3. A configuration one pebble short

Write $\mathbf 0$ and $\mathbf 2$ for the constant vectors. Call an empty vertex a hole.

**Lemma 3 (One large pile).** Let $k\ge 2$. Assume that $X_j$ is Class 0 for $1\le j\le k$ and has the odd two-pebbling property for $1\le j<k$. A configuration on $X_k$ of mass $5^k-1$ with $H>1$ pebbles at $s=\mathbf 2$ and at most one everywhere else solves $r=\mathbf 0$.

**Proof.** Induct on $k$. Assume $r$ is empty, so that it is one of the $H$ holes. If $H$ is even, add a pebble at $s$. The resulting configuration solves $r$ by Class 0. In a solution tree of minimum size, no internal node can be at $s$: its subtree would contain two sibling leaves, necessarily at $s$, and could be replaced by one such leaf. Hence every original leaf at $s$ has another such leaf as sibling. Only an even number of the $H+1$ pebbles at $s$ are used, as desired.

For $k=2$, a path of length four suffices if $H\ge16$. The remaining odd values $3\le H\le15$ are covered by the finite certificate in Section 5. Assume henceforth $k\ge3$, $H$ odd, and suppose that $r$ cannot be solved.

There are $2k$ internally disjoint paths from $s$ to $r$ avoiding all vertices obtained from $s$ by changing a single coordinate to $0$. For each $i$, change coordinate $i$ to $1$, then change the other coordinates from $2$ through $1$ to $0$, one coordinate at a time in cyclic order starting with $i+1$, and finally change $i$ to $0$. Two such paths indexed by $i,j$ could meet internally only when both $i,j$ equal $1$. At that point the sets of coordinates already at $0$ on the two paths are complementary arcs of the other $k-2$ positions, hence different. For the second family, change $i$ to $3$ instead of $1$ and finish via $4$; only coordinate $i$ ever takes values in $\{3,4\}$ on its interior.

A path having no internal hole would carry a pebble to $r$ for two pebbles at $s$, using the singleton at every internal vertex. Thus $H\ge2k+1$. When $H=7$, necessarily $k=3$, and none of the avoided vertices is empty.

Fix a coordinate and cut into five layers indexed by its value. Each layer has $p=5^{k-1}$ vertices. Let $s_i$ and $r_i$ be the vertices in layer $i$ whose other coordinates are all $2$ and all $0$, respectively. Let $h_i$ count the holes in layer $i$ and $\varepsilon_i$ indicate a hole at $s_i$. For $i=0,1,4$, let $K_i$ be the minimum number of extra pebbles at $s_i$ required to solve $r_i$ within that layer. By Class 0, $K_i\le h_i$.

If $K_i=h_i>0$, then adding $h_i-1$ pebbles leaves an unsolvable layer of mass $p-1$ with $h_i-\varepsilon_i$ pebbles at $s_i$. This number is at most one by induction and is positive: if it were zero, $s_i$ would have been the only hole, whereas $r_i$ must be empty. Consequently, $K_i=h_i>0$ forces $h_i\le2$. If equality holds with $K_i=h_i=2$, the two holes are $s_i$ and $r_i$.

Set $w=h_3+h_4$. Failure implies all three inequalities

$$
\begin{aligned}
 4K_0-2+2\varepsilon_1&>H,\\
 2(h_2+K_1)+3&>H,\\
 4(h_3+K_4+1)-2\varepsilon_3&>H.
\end{aligned}
$$

For the first, $K_0\ge1$. Send $2K_0-1+\varepsilon_1$ pebbles from $s$ to $s_1$, then $K_0$ to $s_0$. For the second, send $K_1$ to $s_1$. Retaining $2h_2+3$ at $s$ gives $a\ge p+1$ in layer 2. Produce two at $r_2$ to send one to $r_1$, combine with the layer 1 solution and send one to $r$.

For the third, send $2(h_3+K_4+1)-\varepsilon_3$ from $s$ to $s_3$ and then $K_4$ from $s_3$ to $s_4$. This leaves $2(h_3-\varepsilon_3)+3$ at $s_3$, again giving $a=p+1$ in layer 3. Two at $r_3$ and one at $r_4$ suffice.

If $H=4m+1$, then $h_0\ge K_0\ge m+1$, $w\ge m$ and $h_2+h_1\ge h_2+K_1\ge2m$. Their sum forces $h_0=K_0=m+1$. Since $H\ge7$, this is at least three, impossible.

If $H=4m+3$, the lower bounds are $m+1,m,2m+1$, respectively. Here $h_0=K_0$ is again impossible: either $h_0\ge3$, or $H=7$ and $h_0=2$, which would require a hole at the avoided vertex $s_0$. Thus

$$
 h_0=m+2,\quad K_0=m+1,\quad w=m,\quad K_1=h_1.
$$

The first and third inequalities now force $\varepsilon_1=1$ and $\varepsilon_3=0$. In particular $h_1=2$, with the only holes in layer 1 at $s_1,r_1$. These conclusions hold for every choice of coordinate.

Choose distinct coordinates $i,j,\ell$. Starting at $s$, change $j$ to $3$ and then $i$ to $1$. In layer $1$ of coordinate $i$, change every coordinate except $i,j$ through $1$ to $0$ and finish by changing $j$ through $4$ to $0$. This reaches $r_1$ in that layer. The path obtained with $\ell$ instead of $j$ has disjoint interior: on the first path $j$ lies in $\{3,4\}$ and $\ell$ in $\{0,1,2\}$, and on the other the reverse holds. The first internal vertices are occupied by $\varepsilon_3=0$ for $j$ and $\ell$, and the later ones avoid both holes in layer 1 of $i$. Four pebbles at $s$ therefore supply two at $r_1$ and one at $r$, a contradiction. ∎

## 4. Two pebbles in the next dimension

**Proof of Theorem 1.** Take $d\ge3$ and assume the theorem in all smaller dimensions. As in Section 1, $X_d$ is Class 0. Set the target to $\mathbf 0$ by translation. If the second assertion fails, choose a counterexample of minimum mass with $a>5^d$. Every occupied site is odd: deleting one pebble at a positive even site leaves $a$ unchanged. Also every neighbor of a site with at least three pebbles is occupied, since sending one pebble to an empty neighbor preserves $a$ and decreases the mass.

Fix any coordinate, let $U=X_{d-1}$, $p=5^{d-1}$, and write $F_i$ for the configuration on layer $i$. A column $g\in U$ consists of the five sites with other coordinates $g$. Write $r=\mathbf 0$ in $U$ and call $(i,r)$ the local target. Use the notation

$$
 b_i=b(F_i),\quad \delta_i=a(F_i)-p,\quad
 n_i=|F_i|=p+\delta_i+b_i,\quad b_i\ge\delta_i.
$$

We have $\sum_i\delta_i\ge1$. A transfer of $t$ pebbles to an adjacent layer uses $t$ pairs in the sending layer, with each pebble staying in its column. Two rules apply to the current distribution at every stage:

$$
\begin{aligned}
 a(F)\ge p+t+1&\ \Longrightarrow\ \text{send }t\text{ and still solve for two locally},\\
 |F|\ge p+2t&\ \Longrightarrow\ \text{send }t\text{ and still solve for one locally}.
\end{aligned}
$$

Indeed $b(F)\ge a(F)-p$ and $2b(F)\ge |F|-p$. Each pair sent reduces $a$ by one. The residual assertions follow from the induction hypothesis. Whenever several layers can solve locally, we may perform their solutions independently before combining their outputs.

### Reducing to one large surplus

We must have $\delta_0\le0$. The side $(1,2)$ supplies one pebble to the target if $\delta_1>0$ or $\delta_1+\delta_2>0$. In the first case layer 1 produces two locally. In the second, if $\delta_1\le0$, send $-\delta_1$ from 2 to 1. Layer 1 now has mass at least $p$ and layer 2 still produces two. These give one at $(1,r)$ from layer 2 and one within layer 1, hence one at the target. There is a symmetric test for $(4,3)$.

At least one side passes its test. Two successful sides suffice, as does one with $\delta_0=0$. Reflecting if necessary, write

$$
 \delta_0=-x<0,\quad\delta_4=-v\le0,\quad
 \delta_3=C\le v,\quad w=v-C,\quad \delta_2=B.
$$

Thus $w\ge0$ and $\delta_1+B\ge x+w+1$.

Suppose $A=\delta_1>0$. If $A>x$, layer 1 sends $x$ to 0 and still produces two locally, while layer 0 now solves one. Otherwise $B\ge (x-A)+w+1$, so at least one of $B\ge 2(x-A)+1$ and $B\ge2w+1$ holds.

In the first case send $2(x-A)$ from 2 to 1, keeping two available locally in layer 2. The mass in layer 1 is now at least $p+2x$, so it sends $x$ to 0. Layers 0 and 1 each solve one, which suffices together with the two in layer 2.

In the second case send $2w$ from 2 to 3, keeping two available locally in layer 2. Layer 3 now has mass at least $p+2C+2w=p+2v$ and sends $v$ to 4. Layers 3 and 4 can each solve one. Use the two in layer 2 to obtain a second pebble at $(3,r)$, then a second at $(4,r)$, and hence one at the target. Layer 1 supplies the other directly.

It remains that $\delta_1=-u\le0$. If $B\ge u+2x+1$, send $u+2x$ from 2 to 1 and $x$ from 1 to 0. This again leaves two local outputs in layer 2 and one in each of 1 and 0. We may therefore assume

$$
 u+x+w+1\le B\le u+2x,\qquad x\ge w+1,\qquad B\ge u+2w+2.
$$

### Distributing the pairs of layer 2

Put $r_g=\lfloor F_2(g)/2\rfloor$, $R=\sum_g r_g=b_2\ge B$ and $L=\sum_g\lfloor r_g/2\rfloor$. Call $g$ a donor if $r_g>0$. At every donor, the original entries in layers 1 and 3 are occupied and odd.

If $B\ge u+2w+3$ and $L\ge w+1$, send $2w+2$ from 2 to 3, choosing an even number in each column. This is possible by the definition of $L$, and raises $\delta_3$ to $C+w+1=v+1$. Send $v$ from 3 to 4, retaining two locally in layer 3. Send also $u$ from 2 to 1, retaining two locally in layer 2. Each side now supplies a pebble to the target.

For the remaining cases set $T=B-1$. Choose integers $0\le t_g\le r_g$ of sum $T$ and send $t_g$ from 2 to 1 in column $g$. Layer 2 still produces two locally. Write

$$
 D=F_1+t,\qquad E=F_1+c,\qquad
 0\le c_g\le t_g,\quad \sum_g c_g=u .
$$

Since $|E|\ge p$, it solves $r$. If $b(D)-b(E)\ge x$, Lemma 2 lets us send $x$ pairs from $D$ to 0 retaining a solution in 1, provided $b(E)>0$ or $D(r)$ is odd. This finishes as before. The parity proviso matters only if $u=b_1=0$, since the first donation to an odd site creates a pair. In that case $F_1$ consists entirely of singletons, so we seek $t_r$ even.

When there are at least two donors we can arrange $t_r$ even. If $t_r$ is odd, move one unit of the array from $r$ to another donor with spare capacity. If none exists then every other donor has a positive entry and $r$ has spare capacity since $R>T$; reverse the exchange.

If $L\le w$, use any such $t$ and any feasible $c$. There are at least two donors since $R\ge2w+2$. At initially odd sites the number of new pairs from $t_g$ pebbles is $\lceil t_g/2\rceil$, so

$$
 b(D)=b_1+T-\sum_g\lfloor t_g/2\rfloor
 \ge b_1+u+x,\qquad b(E)\le b_1+u.
$$

This proves the required inequality.

We are left with $B=u+2w+2$, hence $x=w+1$ and $T=u+2x-1$. Let $o(t)$ denote the number of odd entries of $t$. If $T$ is odd, then $o(t)>0$ automatically. For even $T$ with at least two donors, if $t$ is all even, shift one unit from a positive entry to a distinct donor with spare capacity. Such a choice exists: either some donor has zero entry, or all donors have positive entries and at least one has spare capacity. This creates two odd entries. Here $u$ is odd, so the parity proviso is immaterial.

Whenever $o(t)>0$, note that if $u$ is odd then $T$ is even, so $o(t)\ge2$. We can choose $c$ with $o(c)<o(t)$. Remove $T-u=2x-1$ units from $t$: first use one from each odd entry until done or all entries are even. If more removals are needed, use pairs and at most one last unit. In that last case, if an odd number of removals remains, $o(t)$ was even and at least two. Thus

$$
 b(D)-b(E)=\frac{T-u+o(t)-o(c)}{2}\ge x .
$$

### The single donor

Only one donor $g$ is now possible. Either $u$ is odd, or $u=b_1=0$ and $g=r$ (the parity proviso). If $b_1>0$, then $u$ is odd; choose $c_g=u-1$ instead. The mass of $E$ still reaches $p$, $b(E)>0$, and the $2x$ extra pebbles at $g$ in $D$ give $x$ more pairs. Hence $b_1=0$.

If $b_0>0$, then layer 0 needs only $x-1$ additional pebbles to reach mass $p$. The same holds if layer 4 can send it one pebble, or layer 3 can send one through an occupied site of layer 4. These alternatives apply if $b_4>0$ or $b_3>0$ by minimality. In each case send $u+2x-2$ from 2 to 1 and $x-1$ from 1 to 0, retaining two locally in layer 2 and one in each of 0 and 1.

Thus the only pile of size greater than one in the whole graph lies at $(2,g)$. The analysis applies to every coordinate. After reflecting each separately, that pile is at $s=\mathbf 2$. In particular $g\ne r$ in every decomposition and $u$ is odd and positive.

Fix coordinate $i$. Send $B-1=u+2x-1$ pebbles from 2 to 1 in the unique donor column, then $x$ from 1 to 0 in the same column. The original entry in layer 1 there was one. Layer 1 now has mass $p-1$, with $u$ pebbles at the all-twos column and at most one elsewhere. If $u>1$, Lemma 3 gives a local solution in 1, which completes the proof using the two in 2 and one in 0.

Finally suppose $u=1$. Then in the original layer $1$ of coordinate $i$, there is just one hole. It must be the local target, since the residual layer is identical to the original and an occupied target would already give the required solution. Return to the original configuration and use a different coordinate $j$. Displaying coordinates $(i,j)$ only, all others equal to $2$, use

$$
 (2,2)\longrightarrow (2,3)\longrightarrow (1,3)
 \longrightarrow (1,4)\longrightarrow (1,0).
$$

The first interior site is occupied by minimality and the next two by the description of layer $1$ of $i$. This supplies a pebble to layer $0$ of $j$ for one pair of layer $2$ of $j$, without touching layer $1$ of $j$. In the parameters for coordinate $j$, send $u+2x-2$ more pebbles from 2 to 1, then $x-1$ from 1 to 0. The total payment in layer 2 is $u+2x-1=B-1$. This leaves two local outputs there and one in each of 1 and 0, the final contradiction. ∎

## 5. Finite certificate for Lemma 3

Label the vertices of $X_2$ by $5x+y$ for $0\le x,y\le4$. Site 0 is empty and site 12 holds $H$ pebbles. A configuration of mass 24 in Lemma 3 is specified by the set of $24-H$ singletons among the 23 other sites. The number to check, without taking a symmetry quotient, is

$$
 \sum_{H\in\{3,5,7,9,11,13,15\}}\binom{23}{24-H}=3\,913\,703.
$$

The certificate in [traces.txt](traces.txt) consists of 396 lines. A line lists successive pairs $v,w$ for moves from $v$ to $w$. Each move must be along an edge. A single line certifies every configuration that contains the initial pebbles needed for that line.

Here is the exact verification rule. Start with a demand of one pebble at site 0 and zero elsewhere. Read a line backwards. For each move $v\to w$, replace

$$
 D(v)\ \gets\ D(v)+2,\qquad D(w)\ \gets\ \max\{D(w)-1,0\}.
$$

These are the least demands before the move such that it is legal and the resulting distribution meets the later demands. Hence a line is valid from exactly those initial configurations dominating its final backward demand vector.

Each vector has demand zero at site 0 and at most one outside sites 0 and 12. For each $H$ retain vectors with demand at most $H$ at site 12. The unions of supersets of their required singleton sites cover, at the indicated sizes $24-H$, respectively

$$
 253,\ 8\,855,\ 100\,947,\ 490\,314,\ 1\,144\,066,\ 1\,352\,078,\ 817\,190
$$

sets for increasing $H$. These are the full binomial coefficients. The supplied [check.py](check.py) verifies the edges and these inclusions using integer bitsets. Independently, [verify.cpp](verify.cpp) generates witnesses, checks the greatest deficit of each site over all prefixes and propagates each sufficient set to its supersets. Only positive witnesses are used; no completeness assumption on the search is needed.

## Acknowledgment

OpenAI Dot developed the argument, wrote and ran the certificate checks, and assisted in drafting this note. The finite computation covers only the two-dimensional base case of Lemma 3.

## References

- [C] F. R. K. Chung, [Pebbling in hypercubes](https://doi.org/10.1137/0402041), SIAM J. Discrete Math. 2 (1989), 467–472, Question 5 on p. 472.
- [HH] D. S. Herscovici and A. W. Higgins, [The pebbling number of $C_5\times C_5$](https://doi.org/10.1016/S0012-365X(97)00229-X), Discrete Math. 187 (1998), 123–135.
- [M] D. S. Herscovici, [Graham's pebbling conjecture on products of many cycles](https://doi.org/10.1016/j.disc.2007.12.045), Discrete Math. 308 (2008), 6501–6512.
- [H] D. S. Herscovici, [Pebbling Cartesian products of $C_5$](https://doi.org/10.1016/j.disc.2025.114943), Discrete Math. 349 (2026), 114943.

