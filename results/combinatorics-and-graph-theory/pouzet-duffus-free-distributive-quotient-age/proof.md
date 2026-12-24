# The question {#the-question .unnumbered}

For the Boolean lattice $B(n)$, write $FD(n)=J(B(n))$, the lattice of its order ideals. Duffus's 2017 BLAST abstract [@duffus2017 item (5), p. 19] asks whether $FD(n)$ is a quotient. The surrounding examples use orbits under groups of permutations of the Boolean ground set. The 2020 ALGOS abstract and slides [@duffus2020abstract p. 2][@duffus2020slides slide headed *Is $FD(n)$ a quotient or age?*] record the broader formulation about hereditary ages and attribute the question to Maurice Pouzet.

A hereditary equivalence on subsets preserves cardinality and, for each class, the number of subsets of that class in a representative [@pouzetrosenberg1986]. Its age is the poset of classes ordered by containment between representatives. An orbit equivalence under a group of permutations of the ground set is hereditary. We do not address the distinct questions about the Sperner property or symmetric chain decompositions of $FD(n)$.

::: theorem
The following are equivalent for $n\ge0$: $FD(n)$ is a Boolean orbit quotient; $FD(n)$ is an age of a hereditary equivalence on the subsets of a ground set; $n\le2$.
:::

::: proof
*Proof.* Suppose $FD(n)$ is such an age, with ground set $E$. The rank of a class is the size of any representative: strict containment increases cardinality and prefixes of a representative give a chain of that length. In particular $E$ must be finite, with $|E|=2^n$, the height of $J(B(n))$. A class below that of $S$ must occur among the subsets of this particular representative $S$, by heredity.

Color each pair of points of $E$ by its rank-two class. The $n$ colors correspond to the ideals $\{\varnothing,\{i\}\}$. There is exactly one rank-three class above each pair of distinct colors $i,j$, corresponding to the ideal $\{\varnothing,\{i\},\{j\}\}$, and these are all the rank-three classes. Thus every triangle has exactly two colors, and, for a given two-color type, which color repeats is fixed by the equal-counts condition. Write $i\succ j$ when $i$ repeats in type $\{i,j\}$; this defines a tournament.

If $i\succ j\succ k\succ i$, take a representative of the rank-four ideal consisting of $\varnothing$ and the three singletons $i,j,k$. It has a triangle of type $\{i,j\}$ and one of type $\{j,k\}$. Their common edge $uv$ has color $j$. If $x$ and $y$ are the remaining points, the edges $xu,xv$ have color $i$, and we may name $u,v$ so that $yu,yv$ have colors $j,k$, respectively. The triangle $xyu$ forces $xy$ to have color $i$, while $xyv$ forces color $k$. Thus the tournament has no directed 3-cycle, and is a total order. Relabel the colors $1<\cdots<n$ so that in every triangle the largest color occurs exactly twice.

Declare $u\sim_j v$ when $u=v$ or $uv$ has color at most $j$. This is an equivalence: two edges with color at most $j$ cannot be accompanied by a unique larger edge. A $\sim_j$-class consists of at most two $\sim_{j-1}$-classes, as three would give a monochromatic triangle of color $j$. Classes at level $0$ are singletons, so a level-$j$ class has size at most $2^j$. The entirety of $E$ attains this bound at level $n$, forcing two maximum-size subblocks at every positive level. In particular each of its two top subblocks contains a pair of every lower color.

For $n\ge3$, take a pair of color $n-1$ in one top subblock and a pair of color $n-2$ in the other. All four cross edges have color $n$. The four-set class is above exactly the rank-two classes $n,n-1,n-2$. The only size-four ideal of $B(n)$ above those three classes is $\{\varnothing,\{n\},\{n-1\},\{n-2\}\}$. It is above the triangle type $\{n-1,n-2\}$, yet every triangle in the chosen representative has an edge of color $n$. This contradiction excludes $n\ge3$.

For $n=0$, use a one-point ground set; for $n=1$, use the full permutation group of a two-point ground set, giving a three-element chain. For $n=2$, use a four-point ground set partitioned into two pairs and take its partition stabilizer. Its orbit classes are the six sorted occupancy pairs $(a,b)$, $0\le a\le b\le2$. Containment modulo the stabilizer is componentwise order (larger occupancies must be matched to sufficiently large capacities). There is one element at ranks $0,1,3,4$ and two incomparable rank-two elements, both above rank one and below rank three. This is precisely $J(B(2))$. ◻
:::

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent developed the triangle and rank-four obstruction and checked the primary sources. OpenAI Dot prepared this note.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent coordinating OpenAI Dot review verified the two source formulations, the role of count preservation, the tournament and binary-block arguments, and the small positive cases. The priority screen included a separate full export check of Left to Solve. No formal proof-assistant verification is claimed.

#### Part of SLOP.

Small and Large Open Problems in Mathematics with AI at scale [@kravatskiy2026slop].
