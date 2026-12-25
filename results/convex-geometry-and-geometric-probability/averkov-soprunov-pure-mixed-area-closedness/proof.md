# The question

Averkov and Soprunov [Averkov and Soprunov, 2021/2023, Section 7, p. 15 of version 2](https://arxiv.org/pdf/2112.13128v2#page=15) ask:

> Neither do we know if $\mathrm{PMV}(n,2)$ is closed for $n\ge5$.

Here $\mathrm{PMV}(n,2)$ is the set of vectors $(V(K_i,K_j))_{i<j}$ of mixed areas of $n$ nonempty compact convex subsets of $\mathbb R^2$. Points and segments are allowed. The authors establish semialgebraicity of its closure, but leave closedness open. We separate the degenerate limits from those for which the individual areas can be bounded.

**Theorem 1**. For every $n\ge2$, $\mathrm{PMV}(n,2)$ is closed. Every vector in it is realized by a tuple of convex polygons, possibly lower-dimensional, with at most $3(n-1)$ vertices per polygon. In particular $\mathrm{PMV}(n,2)$ is semialgebraic.

# Proof of closedness

Let $v^{(m)}$ be a sequence of pure mixed-area vectors converging to $v$. Write $v_{ij}^{(m)}=V(K_i^{(m)},K_j^{(m)})$ and let $G$ have edge $ij$ when $v_{ij}>0$. If all edges share an endpoint $i$, take 

$$
L_i=[0,e_2],\qquad L_j=[0,2v_{ij}e_1]\quad (j\ne i).
$$

 The mixed area of two segments with vectors $a,b$ is $|\det(a,b)|/2$. Consequently these segments realize $v$, including the cases of a single edge or no edges.

Otherwise for each $i$ there is an edge $jk$ avoiding $i$. Use the planar square mixed-volume inequality (see also [Averkov, Borger and Soprunov, 2020](https://arxiv.org/abs/2002.03065)), 

$$
|A|V(B,C)\le2V(A,B)V(A,C).
$$

 For completeness, put $b=V(A,B)>0$ and $c=V(A,C)>0$. Minkowski's first inequality gives 

$$
4=V(A,B/b+C/c)^2\ge |A|\,|B/b+C/c|
\ge 2|A|V(B,C)/(bc).
$$

 Zero cases follow by adding a disk of radius $\varepsilon$ to each set and taking the limit. Apply the inequality with $A=K_i^{(m)}$, $B=K_j^{(m)}$, $C=K_k^{(m)}$. The denominator $v_{jk}^{(m)}$ stays bounded away from zero, hence 

$$
|K_i^{(m)}|\le 2v_{ij}^{(m)}v_{ik}^{(m)}/v_{jk}^{(m)}
$$

 is uniformly bounded. All individual areas are therefore bounded. The Minkowski sum $S_m=\sum_i K_i^{(m)}$ has area 

$$
|S_m|=\sum_i |K_i^{(m)}|+2\sum_{i<j}v_{ij}^{(m)},
$$

 bounded above uniformly and bounded away from zero because there is a positive limiting edge.

Let $E_m$ be the John ellipse of $S_m$, with center $c_m$. A common determinant-one linear map $A_m$ sends $E_m-c_m$ to a disk of radius $\sqrt{|E_m|/\pi}$. By John's theorem, $S_m-c_m\subset 2(E_m-c_m)$, so $A_m S_m$ has uniformly bounded diameter. Choose $p_i^{(m)}\in K_i^{(m)}$ and put $p_m=\sum_i p_i^{(m)}\in S_m$. The sets $A_m(K_i^{(m)}-p_i^{(m)})$ all contain zero and lie in $A_m(S_m-p_m)$, thus in a fixed ball. Independent translations and the common determinant-one map preserve all mixed areas. Blaschke's selection theorem gives a common subsequence converging in Hausdorff distance to compact convex sets $L_i$, possibly degenerate. Continuity of mixed area yields $V(L_i,L_j)=v_{ij}$. This proves closedness.

# Exact finite polygon realization

The same proof shows that the subset realized by polygons of at most $q=3(n-1)$ vertices is closed: in the star case segments suffice, and otherwise, after normalization, pass to convergent vertex lists of length $q$, repeating vertices as necessary. Their convex hulls converge to convex hulls of the limiting lists.

Approximate arbitrary convex sets by polygons. For any one polygon, its $n-1$ mixed areas with the others are additive and homogeneous under Minkowski addition and dilation. By the planar decomposition into triangles and segments and conic Carathéodory, this vector is attained by a sum of at most $n-1$ dilated triangles or segments, with at most $3(n-1)$ vertices. This is precisely the compression used in [Averkov and Soprunov, 2021/2023, Proposition 7.1 and proof of Theorem 7.2](https://arxiv.org/pdf/2112.13128v2#page=15). Replacing the polygons successively preserves every mixed area; the compressed approximants have the stated uniform vertex bound. Closedness of this restricted set gives an exact realization. Semialgebraicity follows from the original Theorem 7.2.

The new step is compactness in the nonstar case and explicit realization in the star case. The square inequality and finite compression are prior. The later zonoid study [Averkov et al., 2026](https://arxiv.org/abs/2404.02842) concerns other restrictions; we make no claim about the still separate equality $\mathrm{PMV}(n,2)=P_n$ for $n=5,6,7$.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot derived the compactness argument, prepared the proof, and checked the cited original question and related literature.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI Dot review checked all degenerate cases, the inequality, normalization, exact polygon realization, and source scope. No external or formal verification is claimed.
