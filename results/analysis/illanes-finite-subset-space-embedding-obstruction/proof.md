# A lower bound on the embedding dimension of finite subset spaces (1931/2012)

## Question and theorem

Let $F_n(X)$ consist of nonempty subsets of a metric space $X$ having at most $n$ points, with the Hausdorff metric. Multiplicities are discarded.

Illanes, *Models of hyperspaces*, electronically published in 2012, [Question 13.1, p.53](http://topology.nipissingu.ca/tp/reprints/v41/tp41004.pdf#page=16), asks whether $F_n([0,1])$ embeds in $\mathbb R^{n+1}$ for every $n\ge5$. He attributes the question to the [1931 paper of Borsuk and Ulam](https://doi.org/10.1090/S0002-9904-1931-05290-3). [Kovalev's December 2012 preprint](https://arxiv.org/pdf/1212.1698v1#page=1) independently corroborates the attribution. The exact original 1931 wording was inaccessible.

**Theorem.** For every positive integer $n$, the least Euclidean embedding dimension satisfies

$$e_n\ge n+\left\lfloor\frac{n-1}{3}\right\rfloor.$$

In particular, there is no topological embedding into $\mathbb R^{n+1}$ for any $n\ge7$.

## Proof

Put $r=\lfloor(n-1)/3\rfloor$, $k=n-r$. Then $k\ge2r+1$. Let $c_i=i/(k+1)$, $\varepsilon=1/(10(k+1))$, and let $J_i=[c_i-3\varepsilon,c_i+3\varepsilon]$. These $k$ closed intervals are mutually disjoint and contained in $(0,1)$.

Let $H=\{z\in\mathbb R^{2r+1}:\sum_i z_i=0\}$, of dimension $2r$. Denote the median of the entries by $m(z)$ and put $g_i(z)=\max\{z_i-m(z),0\}$ for $i\le2r+1$, and $g_i(z)=0$ otherwise. The median is continuous and odd. At most $r$ coordinates of $g(z)$ are positive, and $g(z)$ and $g(-z)$ have disjoint supports. If $g(z)=g(-z)$, both vanish; all entries equal their median, so $z=0$.

On the unit sphere of $\mathbb R^k\times H$, define

$$
A(w,z)=\bigcup_{i=1}^k
\{c_i+\varepsilon w_i-\varepsilon g_i(z),\
c_i+\varepsilon w_i+\varepsilon g_i(z)\}.
$$

Each displayed pair lies in $J_i$ because $|w_i|\le1$ and $0\le g_i(z)\le2$. At most $r$ pairs have two distinct points, so $A(w,z)$ has at most $k+r=n$ points and is nonempty. This gives a continuous map $A:S^{k+2r-1}\to F_n([0,1])$. Matching like-signed values in each pair yields

$$d_H(A(w,z),A(w',z'))\le\varepsilon\max_i(|w_i-w_i'|+|g_i(z)-g_i(z')|),$$

including when the points coincide.

Suppose $A(w,z)=A(-w,-z)$. Intersecting with $J_i$ retrieves each pair. The midpoint $(\min+\max)/2$ is both $c_i+\varepsilon w_i$ and $c_i-\varepsilon w_i$, hence $w_i=0$. The half-diameters give $g_i(z)=g_i(-z)$, hence $z=0$. This contradicts the unit norm.

Thus the map separates all antipodal pairs. If $F_n([0,1])$ embedded in $\mathbb R^d$ for $d\le k+2r-1$, composing with $A$ and the linear inclusion into $\mathbb R^{k+2r-1}$ would contradict the Borsuk–Ulam theorem. It follows that $d\ge k+2r=n+r$. For $n\ge7$, $r\ge2$. ∎

## Related Work and scope

The sparse-cone antipodal obstruction and product principle are classical in the general formulation of [Volovikov–Shchepin (2005)](https://doi.org/10.1070/SM2005v196n01ABEH000870), especially Lemma 1.5, Theorems 1.2, 2.1–2.2 and Corollary 2.1. The median argument gives a direct elementary version. Here the crucial hyperspace application is the coupling of independent centers to a global budget on two-point splits. Earlier product embeddings in symmetric products of continua and finite graphs were established by [Castañeda-Alvarado–Sánchez-Martínez (2015)](https://doi.org/10.21099/tkbjm/1461270056), Proposition 4.3, and [Corona-Vázquez et al. (2018)](https://doi.org/10.1016/j.topol.2018.04.003). Kovalev's [2015 result](https://doi.org/10.1090/S0002-9939-2014-12280-5) gives finite-dimensional bi-Lipschitz embeddings.

The universal question is refuted, not the classification of every individual dimension; in particular, no result is asserted for the original target in the cases $n=5,6$. The same lower bound applies to $F_n(\mathbb R)$ by restriction. The 1931 source attribution comes from directly accessible 2012 restatements. The general topology mechanism is credited; no absolute priority claim is made.

**AI Usage.** OpenAI Dot developed the construction and proof, checked the historical source and related work, and prepared the exposition.

**AI Reviewers.** A separate OpenAI Dot researcher independently reviewed mathematical correctness, exact source and scoped priority. No formal-verification claim is made.
