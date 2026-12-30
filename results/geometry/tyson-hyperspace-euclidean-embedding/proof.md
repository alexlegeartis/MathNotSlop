# A criterion for Euclidean embeddings of compact-set hyperspaces

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

We characterize the metric spaces whose Hausdorff hyperspaces of nonempty compact sets admit bi-Lipschitz embeddings into finite-dimensional Euclidean spaces. Such a hyperspace is embeddable if and only if it is doubling. This occurs precisely when the underlying space is uniformly disconnected and the total splitting of its chain ultrametric balls at each dyadic scale is uniformly bounded. An explicit compact perfect subset of the real line has a hyperspace bi-Lipschitz embeddable into the line. This answers the Euclidean part of Tyson's Question 3 and its linked Remark 3.15 (2005).

## The question

For a nonempty metric space $(X,d)$, let $\mathcal K(X)$ be the nonempty compact subsets equipped with Hausdorff distance $D_d$. Tyson [Tyson (2005), Question 3, p. 251](https://doi.org/10.4064/fm187-3-3) asks which $X$ have $\mathcal K(X)$ bi-Lipschitz embeddable into some finite-dimensional Euclidean space. The question explicitly refers to Remark 3.15 (p. 239), which asks whether this is possible when $X$ is compact with infinitely many limit points. We answer both linked questions; the separate uniformly convex Banach-space question is not considered.

Define the chain pseudoultrametric
$$
\delta(x,y)=\inf_{x=x_0,\ldots,x_m=y}
          \max_{1\le i\le m}d(x_{i-1},x_i),
$$
where the infimum is over all finite chains with $m\ge1$. The space $X$ is uniformly disconnected when $\eta d\le\delta\le d$ for some $\eta>0$. In this case $\delta$ is an ultrametric. Let $\mathcal P_R$ be its partition into closed balls of radius $R>0$, and let $b_R(U)$ count the closed $R/2$-balls contained in $U\in\mathcal P_R$. Define
$$
B(R)=\sum_{U\in\mathcal P_R}(b_R(U)-1).
$$
A sum of nonnegative terms over an arbitrary index set denotes the supremum of finite subsums, and an infinite $b_R(U)$ contributes $+\infty$.

::: theorem
**Theorem 1.** The following are equivalent.

1. $\mathcal K(X)$ admits a bi-Lipschitz embedding into a finite-dimensional Euclidean space.
2. $\mathcal K(X)$ is doubling.
3. $X$ is uniformly disconnected and $\sup_{R>0}B(R)<\infty$.
:::

## Uniform disconnectedness

Use the definition of doubling in which every closed ball of radius $R$ is covered by at most $M$ closed balls of radius $R/2$; this is equivalent to the open-ball definition by enlarging and iterating the cover. Doubling is invariant under bi-Lipschitz equivalence (iterate the cover in the image and pull it back). Every subspace of a finite-dimensional Euclidean space is doubling: ambient covers can be recentered at points of the subspace with at most twice the radius. Thus (1) implies (2).

Suppose $\mathcal K(X)$ has doubling constant $M$ but $X$ is not uniformly disconnected. For any positive integer $N$, there is a finite chain from $x$ to $y$ at distance $D>0$ whose steps have length less than $D/[4(5N+10)]$. Put $r=D/(5N+10)$. For $1\le i\le N$, let $a_i$ be the first chain point at radial distance at least $5ir$ from $x$. Its distance lies in $[5ir,(5i+1/4)r)$. Let $b_i$ be the first subsequent point whose distance from $a_i$ is at least $r$. This exists because $d(a_i,y)>r$, and the step bound yields
$$r\le d(a_i,b_i)<5r/4.$$
The radial distances of both $a_i$ and $b_i$ lie in $[(5i-5/4)r,(5i+3/2)r)$. Radial intervals for different $i$ are separated by at least $9r/4$, so all distances between different pairs exceed $r$.

Choose one point from each pair $\{a_i,b_i\}$, forming $2^N$ finite compact sets. They all lie in the Hausdorff ball of radius $5r/4$ about $\{a_1,\ldots,a_N\}$ and their mutual Hausdorff distances are at least $r$: a differing pair supplies an unmatched point, with every other pair farther away. Two iterations of doubling give at most $M^2$ covering balls of radius $5r/16$. Each has diameter less than $r$, so $2^N\le M^2$, a contradiction for arbitrarily large $N$.

Hence $\eta d\le\delta\le d$. Concatenating chains proves the ultrametric inequality for $\delta$. The metrics induce the same topology and have the same compact subsets; taking directed infima and suprema gives
$$\eta D_d\le D_\delta\le D_d.$$
In particular, $\mathcal K(X)$ with distance $D_\delta$ remains doubling.

## Counting occupied balls

For an ultrametric $\delta$, let $I_R(A)$ be the set of classes in $\mathcal P_R$ met by $A\in\mathcal K(X)$. This is a finite nonempty set: the balls are also open and cover the compact set. Since nearest points in a compact set exist,
$$D_\delta(A,C)\le R
\quad\Longleftrightarrow\quad I_R(A)=I_R(C).$$
Indeed, equality of masks provides a point in the other set within distance $R$ of each point, and the reverse direction follows from nearest points. This also shows that $D_\delta$ is an ultrametric.

Thus a closed $R$-ball in $\mathcal K(X)$ is specified by a fixed finite mask $I\subset\mathcal P_R$. Its distinct $R/2$-subballs correspond to independent choices of nonempty subsets of the $b_R(U)$ finer classes for each $U\in I$. When all $b_R(U)$ are finite, every choice is realized by a finite set of representatives. The exact number of subballs is
$$\prod_{U\in I}(2^{b_R(U)}-1).$$
If one $b_R(U)$ is infinite, arbitrarily many distinct subballs are already realized by finite sets in $U$.

If $\mathcal K(X,D_\delta)$ is doubling with constant $M'$, this product is at most $M'$ for every finite nonempty $I$ (an ultrametric ball of radius $R/2$ cannot meet two distinct $R/2$-subballs). In particular every $b_R(U)$ is finite. The inequality $2^{b-1}\le2^b-1$ implies
$$\sum_{U\in I}(b_R(U)-1)\le\log_2 M'.$$
Taking the supremum over finite $I$ proves the uniform bound on $B(R)$.

Conversely, if $B(R)\le B_0$ for all $R>0$, then $2^b-1\le3^{b-1}$ for integers $b\ge1$ gives at most $3^{B_0}$ subballs in every closed $R$-ball. This proves doubling of $\mathcal K(X,D_\delta)$, hence of $\mathcal K(X,D_d)$. We have proved (2) if and only if (3). A doubling ultrametric space admits a bi-Lipschitz embedding into finite-dimensional Euclidean space by the classical ultrametric embedding theorem [Assouad (1983)](https://www.numdam.org/item/BSMF_1983__111__429_0/) and [Luukkainen–Movahedi-Lankarani (1994), Proposition 3.3 and Theorem 3.8](https://doi.org/10.4064/fm-144-2-181-193). Apply it to $\mathcal K(X,D_\delta)$ and transfer the embedding to $D_d$. This proves (3) implies (1).

## A perfect subset of the line

Let $X_0=\{0,1\}^{\mathbb N}$ and list all finite binary words $w_1,w_2,\ldots$ in breadth-first order, starting with the empty word. Starting from the partition $\Pi_0=\{X_0\}$, at stage $n$ replace just the cylinder $[w_n]$ by its two children. The resulting partitions $\Pi_n$ are finite and nested and eventually refine each fixed-depth cylinder partition. For $x\ne y$ let $n(x,y)$ be their first separation stage and set $\delta_0(x,y)=5^{-n(x,y)}$, and $\delta_0(x,x)=0$. Agreement through each stage is transitive, giving the ultrametric inequality. Its topology is the product topology, so $X_0$ is compact and perfect.

For $A\in\mathcal K(X_0)$ define the digit $d_n(A)$ at split $n$ to be zero if the parent $[w_n]$ is unoccupied or only its left child is occupied, one if only its right child is occupied, and two if both children are occupied. Whether the parent is occupied is determined by the previous masks, starting with the occupied root. Therefore the first differing digits for $A,C$ occur at their first differing masks. Identical masks at every stage force $A=C$ because these partitions form a clopen base and compact subsets are closed.

If the first differing mask is at $n$, the Hausdorff distance is $5^{-n}$: agreement at $\Pi_{n-1}$ gives the upper bound, and a cell occupied by only one set at $\Pi_n$ gives the lower bound. Define
$$F(A)=\sum_{n\ge1}d_n(A)5^{-n}.$$
At the first differing index, the leading difference is between $5^{-n}$ and $2\cdot5^{-n}$ in magnitude. The tail has magnitude at most $2\sum_{k>n}5^{-k}=5^{-n}/2$. Consequently
$$\frac12D_{\delta_0}(A,C)\le|F(A)-F(C)|\le\frac52D_{\delta_0}(A,C).$$

The singleton map $j(x)=F(\{x\})$ embeds $X_0$ bi-Lipschitz into $\mathbb R$. Its image $X=j(X_0)$ is compact and perfect. Taking images of compact subsets under $j$ transfers the Hausdorff metrics bi-Lipschitz, hence $\mathcal K(X)$ embeds bi-Lipschitz into $\mathbb R$. In terms of Theorem 1, at most one split occurs in each scale interval $(R/2,R]$, so $B(R)\le1$ for the example with metric $\delta_0$.

## Related work

Bandt [Bandt (1986), Product Lemma and Theorem 1, p. 176; Propositions 1–2, p. 177](https://doi.org/10.1002/mana.19861290116) established local product and packing principles for Hausdorff hyperspaces, and used finite metric dimension (doubling) in §4. The chain argument above applies separated-pair packing to arbitrary fine metric chains, while the ultrametric argument counts the total number of splits across all occupied balls. Tyson's Proposition 2.4 already uses the ultrametricity of the Hausdorff distance, and his Theorems 2.8 and 3.2 and Lemmas 3.1 and 3.5 use lacunary scalar codes for isolated points and finitely many limit points, crediting Reiter and Reiter (Reiter and Reiter (1996)). The one-split-at-a-time code above extends this approach to a perfect compact space. The Euclidean embedding theorem for doubling ultrametrics is classical [Assouad (1983)](https://www.numdam.org/item/BSMF_1983__111__429_0/) and [Luukkainen–Movahedi-Lankarani (1994)](https://doi.org/10.4064/fm-144-2-181-193).

Movahedi-Lankarani [Movahedi-Lankarani (2025), Corollary 5.3 and Example 5.4](https://arxiv.org/abs/2512.16820v1) discusses bi-Hölder Hilbert embeddings and a single-limit-point example in the plane. The related work of Kovalev and Tyson [Kovalev–Tyson (2007)](https://doi.org/10.1090/conm/432/08305) concerns hyperbolic and quasisymmetric structure; Tyson's original paper (p. 252) describes their regulated-hyperspace problem for connected spaces. Zapf's thesis [Zapf (2011)](https://doi.org/10.18297/etd/1632) concerns Cantor approximations and fractal dimensions of hyperspaces. These settings are distinct from the stated doubling criterion. No claim is made concerning the uniformly convex Banach-space part of Question 3, the other questions in §5, the minimum target Euclidean dimension in general, or the optimal modulus in Question 2.7.

## AI Usage

OpenAI Dot developed the chain obstruction, the splitting criterion, and the perfect-set construction.

## AI Reviewers

An independent OpenAI Dot review checked the mathematical proof, the original questions, and attribution to related work.
