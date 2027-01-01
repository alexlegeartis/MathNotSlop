# A lower bound on the embedding dimension of finite subset spaces (1931/2012)

Alexey Kravatskiy

Research led by OpenAI Dot

First published 28 December 2026; revised 1 January 2027

## Abstract

We prove that the Euclidean embedding dimension of the space $F_n([0,1])$ of nonempty subsets of the interval having at most $n$ points is at least $n+\lfloor(n-1)/3\rfloor$. In particular, it does not embed in $\mathbb R^{n+1}$ for any $n\ge7$. This refutes the universal embedding question attributed to Borsuk and Ulam (1931) and restated by Illanes (2012). The proof couples independent cluster centers to a global bound on the number of two-point splits and applies the Borsuk–Ulam theorem.

For a metric space $X$, write $F_n(X)$ for the space of nonempty finite subsets of $X$ of cardinality at most $n$, with the Hausdorff metric. Multiplicities are discarded. Borsuk and Ulam ([2](https://doi.org/10.1090/S0002-9904-1931-05290-3)) showed that $F_n([0,1])$ does not embed in $\mathbb R^n$ for $n\ge4$ (see Kovalev ([8](https://arxiv.org/abs/1212.1698v1), arXiv v1, p. 1)). Illanes ([6](https://topology.nipissingu.ca/tp/reprints/v41/tp41004.pdf), p. 53, Question 13.1), in a survey electronically published in April 2012, records that $F_4([0,1])$ embeds in $\mathbb R^5$ and asks:

> Is $F_n([0,1])$ embeddable in $\mathbb R^{n+1}$ for every $n\ge5$?
> — [Illanes (2012/13), Question 13.1, p. 53](https://topology.nipissingu.ca/tp/reprints/v41/tp41004.pdf#page=16) [6]; attributed to Borsuk and Ulam (1931).

Illanes attributes the question to the last paragraph of the 1931 paper. Haratomi ([5](https://doi.org/10.4099/jjm1924.9.0_103), p. 103) already attributes the general question to Borsuk and Ulam and proves the embedding for $n=4$. Kovalev's December 2012 preprint ([8](https://arxiv.org/abs/1212.1698v1), arXiv v1, p. 1) independently reports the same question. The exact wording in 1931 was not accessible for comparison. Kovalev's Theorem 1.1 moreover gives a bi-Lipschitz embedding of $F_n(\mathbb R)$ in finite-dimensional Euclidean space, so the least embedding dimension of $F_n([0,1])$ is well defined by restriction.

**Theorem 1.** For every integer $n\ge1$, if $F_n([0,1])$ admits a continuous injection into $\mathbb R^d$, then 

$$
d\ge n+\left\lfloor\frac{n-1}{3}\right\rfloor.
$$

In particular its least Euclidean embedding dimension $e_n$ obeys the same bound, and $e_n>n+1$ for every $n\ge7$. The lower bound also holds for $F_n(\mathbb R)$.

*Proof.* The idea is to move $k$ disjoint clusters independently, while allowing only $r$ of them to split into two points. The resulting space retains a $k$-dimensional cube of centers and a sparse cone of splitting directions. To construct an antipode-separating map, we choose the splitting directions using a median.

Put $r=\lfloor(n-1)/3\rfloor$ and $k=n-r$, so that $k\ge 2r+1$. Choose $c_i=i/(k+1)$ for $1\le i\le k$ and $\varepsilon=1/(10(k+1))$. The intervals 

$$
J_i=[c_i-3\varepsilon,c_i+3\varepsilon]
$$

are mutually disjoint and lie in $(0,1)$, because the center spacing is $10\varepsilon$.

Let $H=\{z\in\mathbb R^{2r+1}:\sum_i z_i=0\}$. Write $m(z)$ for the median entry of $z$, with ties allowed. The median is odd and continuous: changing all entries by at most $\delta$ changes every order statistic by at most $\delta$, as follows by comparing the numbers of entries below each threshold. Define 

$$
g_i(z)=\begin{cases}
 \max\{z_i-m(z),0\},&1\le i\le 2r+1,\\
 0,&2r+1<i\le k .
 \end{cases}
$$

At most $r$ entries are strictly above the median, so at most $r$ of the $g_i$ are positive. Since $m(-z)=-m(z)$, $g(z)$ and $g(-z)$ have disjoint supports. Equality of these two vectors forces both to be zero, hence every coordinate of $z$ equals its median, and $z=0$ by the zero-sum condition.

Take the Euclidean unit sphere in $\mathbb R^k\times\mathbb R^{2r}$, of dimension $k+2r-1$. For a point $(w,y)$ on this sphere set 

$$
z_j=\frac{y_j}{2r+1}\ (1\le j\le 2r),\qquad
 z_{2r+1}=-\frac{\sum_{j=1}^{2r}y_j}{2r+1}.
$$

This is a continuous odd linear map from the $y$-coordinates to $H$ with trivial kernel. Each $|w_i|\le1$ and each $|z_j|\le1$, including the last coordinate. If $r=0$, the $y$-tuple is empty and $z$ is the single zero entry. Now put 

$$
\begin{split}
 A(w,y)&=\bigcup_{i=1}^{k} A_i(w,y),\\
 A_i(w,y)&=\{c_i+\varepsilon w_i-\varepsilon g_i(z),\,
                  c_i+\varepsilon w_i+\varepsilon g_i(z)\}.
 \end{split}
$$

Because $0\le g_i(z)\le2$, each $A_i$ lies in its own $J_i$. It is a singleton if $g_i(z)=0$ and has two points otherwise. Thus $A$ has at least $k$ and at most $k+r=n$ points. Matching the lower and upper endpoints within each labeled cluster gives 

$$
d_H(A(w,y),A(w',y'))\le
 \varepsilon\max_i\bigl(|w_i-w_i'|+|g_i(z)-g_i(z')|\bigr),
$$

where $z'$ is obtained from $y'$ by the same map. Both directed Hausdorff bounds follow by matching each displayed value with its counterpart, also when the two values coincide. Consequently $A:S^{k+2r-1}\to F_n([0,1])$ is continuous for the actual Hausdorff metric.

Suppose $A(w,y)=A(-w,-y)$. Intersecting with $J_i$ recovers $A_i$ separately on each side. Its midpoint, defined as $(\min A_i+\max A_i)/2$, is both $c_i+\varepsilon w_i$ and $c_i-\varepsilon w_i$. Hence $w=0$. Its half-diameter is both $\varepsilon g_i(z)$ and $\varepsilon g_i(-z)$, so $g(z)=g(-z)$ and the median argument gives $z=0$, hence $y=0$. This contradicts the unit norm. Thus $A$ separates every antipodal pair.

If a continuous injection $f:F_n([0,1])\to\mathbb R^d$ existed with $d\le k+2r-1$, compose $A$ with $f$ and the usual injective coordinate inclusion into $\mathbb R^{k+2r-1}$. The resulting continuous map from $S^{k+2r-1}$ would have no antipodal coincidence. This contradicts the Borsuk--Ulam theorem ([1](https://doi.org/10.4064/fm-20-1-177-190); [9](https://doi.org/10.1080/00029890.1997.11990730)). When $k+2r-1=0$ the same assertion follows directly because the codomain is a single point. Hence 

$$
d\ge k+2r=n+r.
$$

For $n\ge7$, $r\ge2$, proving the negative answer. The inclusion $F_n([0,1])\subset F_n(\mathbb R)$ is isometric, since the Hausdorff distance uses the same point-pair distances; restricting a continuous injection gives the same lower bound on the line. ◻

## Related work and scope

The abstract sparse-cone obstruction is due to Volovikov and Shchepin ([10](https://doi.org/10.1070/SM2005v196n01ABEH000870), Lemma 1.5, Theorems 1.2, 2.1–2.2, and Corollary 2.1). More precisely, for $r\ge1$, let $\Delta_{2r}^{r-1}$ be the $(r-1)$-skeleton of the simplex with $2r+1$ vertices. Its cone can be realized by nonnegative vectors in $\mathbb R^{2r+1}$ with at most $r$ positive entries and sum at most one. Taking these vectors as the split sizes and $w\in[-1,1]^k$ in the same cluster formula embeds the product of this cone and a $k$-cube into $F_n([0,1])$: the cardinality bound and recovery of midpoints and half-diameters prove continuity and injectivity, and the domain is compact. Their Theorem 2.1 gives embedding dimension $2r$ for the cone, and their product principle adds the $k$ cube dimensions. This yields exactly our lower bound. For $r=0$ the cube of centers alone suffices. Our proof gives a direct median-coordinate version of that sparse-cone antipodal construction in this application; the general embedding obstruction is not new.

Castañeda-Alvarado and Sánchez-Martínez ([3](https://doi.org/10.21099/tkbjm/1461270056), Proposition 4.3, p. 203) embed products of disjoint homeomorphic subcontinua into symmetric products. Corona-Vázquez et al. ([4](https://doi.org/10.1016/j.topol.2018.04.003)) study product embeddings for finite graphs. The present application permits a varying number of points and a common cardinality budget across clusters. The bound improves the classical $n+1$ lower bound when $n\ge7$, but does not determine $e_n$ exactly or decide embeddability in $\mathbb R^{n+1}$ for the individual cases $n=5,6$. Illanes's later chapter on hyperspace models ([7](https://doi.org/10.1007/978-3-031-91011-1_10)) was not available in full for comparison. No assertion of exhaustive priority is made.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/596d9a5416f279a821498f30a0a6e89c290f380f/results/analysis/illanes-finite-subset-space-embedding-obstruction/lean) verifies the actual finite-subset Hausdorff space, median and cluster construction, antipodal separation on the explicitly parameterized sphere, continuity and the embedding obstruction from the Borsuk--Ulam theorem, including the zero-dimensional boundary case. The latter theorem ([1](https://doi.org/10.4064/fm-20-1-177-190); [9](https://doi.org/10.1080/00029890.1997.11990730)) is an explicitly typed established input; Kovalev's finite-dimensional embedding theorem ([8](https://arxiv.org/abs/1212.1698v1), arXiv v1, Theorem 1.1) is a second typed input used only to define the least embedding dimension. Both implications, with those inputs, were checked in five independently replayed modules. No claim is made that the two input theorems are themselves proved by this formalization. Mario Ullrich's earlier [`borsukUlam`](https://github.com/mario-ullrich/Lean-ContMeasurements/blob/4905ab37892a2488a4d11b0a803a445778d9d9db/BasicResults/BorsukUlam.lean#L462) declaration gives the odd-map form of the first input (2026). It implies the coincidence form by taking the odd difference of the two opposite values on the sphere and extending it by zero off the sphere. We inspected that source but did not import or replay it here.

## AI Usage

OpenAI Dot developed the finite-cluster proof, checked the historical formulation and related literature, and prepared the exposition and formalization.

## AI Reviewers

Separate OpenAI Dot researchers checked the mathematical argument, the exact source question, the related literature and the formalization; the latter was independently replayed. This is AI review, not human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/analysis/illanes-finite-subset-space-embedding-obstruction/note.pdf) proved the same lower bound. This revision makes the bounded odd sphere parameterization explicit, clarifies the prior cone-product mechanism and records the exact formalization and its two established inputs.

## References

1. Karol Borsuk. Drei Sätze über die n-dimensionale euklidische Sphäre. *Fundamenta Mathematicae* 20:177–190, 1933. [Source](https://doi.org/10.4064/fm-20-1-177-190).

2. Karol Borsuk and Stanisław Ulam. On symmetric products of topological spaces. *Bulletin of the American Mathematical Society* 37(12):875–882, 1931. [Source](https://doi.org/10.1090/S0002-9904-1931-05290-3).

3. Enrique Castañeda-Alvarado and Javier Sánchez-Martínez. Embedding products in symmetric products of continua. *Tsukuba Journal of Mathematics* 39(2):199–206, 2015. [Source](https://doi.org/10.21099/tkbjm/1461270056).

4. Florencio Corona-Vázquez, Russell Aarón Quiñones-Estrella, Javier Sánchez-Martínez, and Hugo Villanueva. Embedding products into symmetric products of finite graphs. *Topology and its Applications* 241:162–171, 2018. [Source](https://doi.org/10.1016/j.topol.2018.04.003).

5. Keitaro Haratomi. On a topological problem. *Japanese Journal of Mathematics: Transactions and Abstracts* 9:103–110, 1932. [Source](https://doi.org/10.4099/jjm1924.9.0_103).

6. Alejandro Illanes. Models of hyperspaces. *Topology Proceedings* 41:39–64, 2013. [Source](https://topology.nipissingu.ca/tp/reprints/v41/tp41004.pdf).

7. Alejandro Illanes. Models of Hyperspaces. In *Continuum Theory*, Universitext, pp. 113–135. Springer, Cham, 2025. [Source](https://doi.org/10.1007/978-3-031-91011-1_10).

8. Leonid V. Kovalev. Symmetric products of the line: embeddings and retractions. *Proceedings of the American Mathematical Society* 143(2):801–809, 2015. [arXiv:1212.1698v1](https://arxiv.org/abs/1212.1698v1). [Source](https://doi.org/10.1090/S0002-9939-2014-12280-5).

9. Francis Edward Su. Borsuk–Ulam implies Brouwer: a direct construction. *American Mathematical Monthly* 104(9):855–859, 1997. [Source](https://doi.org/10.1080/00029890.1997.11990730).

10. A. Yu. Volovikov and E. V. Shchepin. Antipodes and embeddings. *Sbornik: Mathematics* 196(1):1–28, 2005. [Source](https://doi.org/10.1070/SM2005v196n01ABEH000870).
