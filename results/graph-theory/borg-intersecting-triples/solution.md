# Borg's Conjecture for Intersecting Triples (2013)

Alexey Kravatskiy · 15 December 2026

Let $H$ be a nonempty finite family of triples. A pair is *supported* if it lies in a triple of $H$; its *codegree* is the number of such triples. Write $d_H(x)$ for the number of triples containing $x$ and $\Delta=\max_x d_H(x)$. An intersecting family is *noncentred* if its members have empty total intersection.

**Theorem.** Suppose every supported pair of $H$ has codegree at least an integer $q\ge4$. Some largest noncentred intersecting subfamily has one of the two forms
$$
 M(x;Y)=\{Y\}\cup\{E\in H:x\in E,\ E\cap Y\ne\varnothing\},
 \qquad
 T(C)=\{E\in H:|E\cap C|\ge2\},
$$
where $Y\in H,\ x\notin Y$, or $C$ is a three-set. Moreover, for every noncentred intersecting subfamily of $f$ triples,
$$
 \Delta\ge
 \max\left\{\binom{q+1}{2},\,1+\frac{(q+2)(f-1)}6\right\}.
$$
The chosen maximizer is noncentred. The theorem does not classify all maximizers.

## Borg's conjectures for triples

Let $\mathcal H$ be a hereditary family with minimum facet size $m\ge6$, and take $H=\mathcal H^{(3)}$, its triple level. Every supported pair extends in a facet to at least $m-2$ triples. In [Borg's strong form, Conjecture 2.4 (2013)](https://staff.um.edu.mt/peter.borg/publications/comp%20her%20fam%20revised.pdf#page=7), the desired family comprises the host triples through $x$ that meet $Y$ together with the host triples containing $Y$, where $Y\in\mathcal H$, $1\le|Y|\le3$, $x\notin Y$. For $M(x;Y)$ take $|Y|=3$. For $T(C)$ take $x\in C$ and $Y=C\setminus\{x\}$. All three core pairs are supported when $T(C)$ is noncentred: if a pair is missing, all members contain the opposite vertex. Thus the required $Y$ belongs to $\mathcal H$. Both forms have a two-element cover, proving the weak form (Conjecture 2.2) as well. The weak form for triples was already a consequence of the classical ten-triple bound and the existence of a ten-member example with a two-element cover on a six-set.

With $D_0=\binom{m-1}{2}$, the affine bound gives
$$
 \frac f\Delta\le \frac6m+\frac{1-6/m}{D_0}
        =\frac{3m-8}{D_0},
 \qquad
 \Delta-f\ge(1-6/m)(D_0-1)=\binom{m-4}{2}-1.
$$
An $m$-element simplex with $f=|T(C)|=3m-8$ attains both. Applied to an independence complex, the inequalities give the triple case of the [Holroyd–Talbot star inequality](https://arxiv.org/pdf/math/0307073#page=9) and its strict form for $m\ge7$. [Peng and Wu, Section 3](https://github.com/zxcipo753/exterior-rank-hereditary-ekr-and-trees/blob/v1.0.0/manuscript/exterior_rank_hereditary_ekr_and_trees.tex#L150-L192) already prove those hereditary star results. They also split two-cover families into a three-core case and a small-exception case; their exchange count on the core gives the same exterior-link coefficient used below. The replacement argument gives Borg's stronger form and works with ambient codegrees. The same additive gap for compressed hosts is already in [Borg's proof of Theorem 1.4 from Theorem 1.5](https://staff.um.edu.mt/peter.borg/publications/comp%20her%20fam%20revised.pdf#page=5).

## Replacing a noncentred family

Let $\mathcal F$ have $f$ triples. If $f\le3q-2$, take any $C\in H$. Summing the codegrees of its pairs counts $C$ three times and every other member of $T(C)$ once, so $|T(C)|\ge3q-2$. The triple $C$ misses every external vertex, and each core vertex is missed by an external extension of the opposite pair. Hence this replacement is noncentred.

Suppose $f>3q-2\ge10$. Every member is a cover, and [Frankl–Ota–Tokushige, Appendix §4.2](https://www.renyi.hu/~pfrankl/j79.pdf#page=9) gives at most ten triples at covering number three. Thus $\mathcal F$ has a cover $\{x,y\}$. Let $A$ be the pairs obtained from its $x$-exclusive triples by removing $x$; define $B$ from its $y$-exclusive triples. They are cross-intersecting. Exchange $x,y$ if necessary so $a=|A|\ge b=|B|\ge1$, and let $c=f-a-b$ count the triples containing both $x$ and $y$.

For a witness $Y=\{y,u,v\}$ with $uv\in B$, the family $M(x;Y)$ retains the $c$ common triples. It is large enough if at least $a+b-1$ edges of the host link at $x$ avoid $y$ and meet $\{u,v\}$. If $c>0$, the replacement is noncentred: the supported pair $xy$ supplies at least $q$ triples intersecting exactly in $\{x,y\}$ as a family, the witness misses $x$, and an old $A$-triple misses $y$. A supported pair $xu$ supplies at least $q-1$ link edges through $u$ avoiding $y$, or at least $q-2$ avoiding both $y$ and one additional vertex.

- If $b=1$, the replacement contains $\mathcal F$.
- Suppose $B$ is a star at $w$ with $b\ge2$. If $b\ge3$, every pair of $A$ contains $w$. Whenever all do, $\mathcal F\subseteq T(\{x,y,w\})$. Otherwise $B=\{wu,wv\}$ and $uv\in A$ is the only old pair avoiding $w$. For the witness $ywu$, count the $a-1$ old pairs through $w$ and at least $q-2$ host pairs through $u$ avoiding $y,w$. They give at least $a+1=a+b-1$. If $c=0$, then $a=f-2>8$. Each collection contains at least two pairs, so the lifted triples together share only $x$, which is absent from the witness.
- If $B$ has no common point and its edges meet pairwise, it is a triangle; cross-intersection and $a\ge b$ force $A$ to be the same triangle. Otherwise, fix two disjoint pairs of $B$; $A$ lies among their four transversals. If $a=4$, the only pairs hitting all four are the two original pairs, so $b=2$. Otherwise $a\le3$ and $b\le3$. In all these cases $a+b\le6$, hence $c>0$. At $a\ge3$, choose a pair in $B$ whose two endpoints occur in $A$: any triangle edge works, and any three transversals of the disjoint pairs use all four endpoints. The two endpoint counts give at least $2(q-1)-1\ge5$ host pairs, subtracting at most their mutual pair. At $a=2$, also $b=2$; one supported endpoint gives at least $q-1\ge3$ host pairs.

This proves the maximizer assertion. Above $3q-2$, it either contains $\mathcal F$ in a three-core family or replaces it by a noncentred Hilton–Milner family.

## The affine bound

Each nonempty vertex link has at least $q+1$ vertices of positive degree, all of degree at least $q$. Thus $\Delta\ge\binom{q+1}{2}$. The two bounds coincide at $f=3q-2$, so below that size the constant bound suffices. For larger $f$ it is enough to prove the affine bound for the replacements, since it increases with $f$.

For $M(x;Y)$ of size $f$, at least $f-4$ link edges cross from $Y$ to its exterior, since at most three of the $f-1$ meeting $Y$ lie inside $Y$. At least $(f-4)/3$ external vertices are therefore adjacent to $Y$. Each has at least $q-3$ neighbours outside $Y$ in the link, so
$$
 d_H(x)\ge f-1+\frac{(q-3)(f-4)}6
 =1+\frac{(q+2)(f-1)}6+\frac{f-3q+2}6.
$$
This is strict for $f>3q-2$.

For $T(C)$ of size $f$, set $h=\mathbf 1_{C\in H}$. At each $v\notin C$, let $p(v)$ count the core pairs extending to $v$ and $s(v)$ their incident core vertices. Then $s(v)\ge p(v)$, with equality exactly at $p(v)=0,3$, and $\sum_v p(v)=f-h$. For $i\in C$, let $G_i$ be its link graph restricted to the exterior of $C$, with $e_i$ edges. If $i$ occurs in a core pair extending to $v$, then $v$ has at least $q-2$ neighbours in $G_i$. Thus
$$
 2\sum_{i\in C}e_i\ge(q-2)\sum_{v\notin C}s(v)\ge(q-2)(f-h).
$$
The sum of the core-star sizes is $3h+2(f-h)+\sum_i e_i$. Dividing by three gives
$$
 \Delta\ge h+\frac{(q+2)(f-h)}6
       \ge 1+\frac{(q+2)(f-1)}6.
$$

## When equality holds

Suppose $f>3q-2$ and equality holds on the affine bound. Strictness rules out the $M$ replacement, and a proper enlargement to $T(C)$ would increase the right-hand side. Thus $\mathcal F=T(C)$. Every external vertex extending any core pair extends all three. If $U$ is their set, each $G_i$ is $(q-2)$-regular on $U$ with no other nonisolated vertices, by equality in both link counts. The triple $C$ must be present when $q>4$, and all three core stars are largest. Equivalently, no external star exceeds $h+(q+2)|U|/2$. Conversely, these conditions give that value of $\Delta$ and $f=h+3|U|$, so they suffice for equality.

In a hereditary host set $q=m-2$. A facet extending a core-pair triple with external vertex $v$ supplies at least $|\mathrm{facet}\setminus C|-1$ neighbours in a participating external link. Since this is at most $m-4$, the facet must contain $C$ and have size $m$. Thus $C$ is present even at $m=6$. The $m-3$ external vertices of each such facet form a complete component of every $G_i$, so these parts are disjoint or identical and cover $U$. A facet meeting any core point gives a clique of at least $m-3$ vertices in its external link, and hence is exactly $C$ plus one of these parts. Other facets may avoid the core, provided their vertices' full stars do not exceed the core degree.

Conversely, take $k\ge1$ disjoint sets of size $m-3$ and join each to the same core $C$ as a facet. Then
$$
 f=1+3k(m-3),\qquad \Delta=1+\frac{km(m-3)}2.
$$
These are the triple case of [Borg's construction, Proposition 2.1](https://staff.um.edu.mt/peter.borg/publications/comp%20her%20fam%20revised.pdf#page=6), and attain the affine line for unbounded $f$. They also arise from a graph with all edges between different external parts and no other edges.

If $\Delta=\binom{m-1}{2}$ in a hereditary host, every facet has size $m$ and distinct facets are disjoint; otherwise some vertex star is larger. An intersecting family therefore lies in one facet. At $f=3m-8$ and $m>6$, the equality families there are the [classical Hilton–Milner families for triples](https://doi.org/10.1093/qmath/18.1.369): $M(x;Y)$ and $T(C)$. At $m=6$, an intersecting family of size ten chooses one triple from each complementary pair, subject to noncentrality.

For an arbitrary host the facet conclusion fails. Delete the seven Fano lines from all triples on seven vertices and let $C$ be a deleted line. The minimum codegree is four, every star has size twelve, and the noncentred $T(C)$ has twelve triples although $C\notin H$. Its external link graphs are four-cycles.


The threshold `q=4` is sharp: for the complete host on five vertices, every supported pair has codegree 3. Its ten triples pairwise intersect and have empty total intersection, whereas both candidate forms have size seven. The largest star has size six, so the affine inequality also fails at `q=3`.

## AI Usage

OpenAI Dot used GPT-6.3 Astra (Max reasoning) to develop the replacement argument and draft the note.

## AI Reviewers

A separate GPT-6.3 Astra reviewer (Max reasoning) checked the replacement argument, the positive-codegree extension, and the equality cases.
