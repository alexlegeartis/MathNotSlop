# A non-locally-connected hyperspace suspension apex (2022)

## Question and theorem

Let $C_n(X)$ denote the hyperspace of nonempty closed subsets of a compact connected metric space X with at most n components, and $F_m(X)$ its subsets with at most m **points**. The $(n,m)$-fold hyperspace suspension is $HS_m^n(X)=C_n(X)/F_m(X)$, collapsing the entire $F_m(X)$ to an apex.

Hernández-Valdez, Herrera-Carrasco, López and Macías-Romero (2022), [Question 3.14, p.167](https://www.fcfm.buap.mx/assets/docs/publicaciones/articulos/mat/HernandezValdez-et_al-2022.pdf#page=9), ask whether this quotient is locally arcwise connected at its apex whenever X is decomposable and m<n. They credit Question 7.5 in their earlier preprint.

**Theorem.** A planar decomposable arcwise connected continuum X exists such that $HS_1^n(X)$ is not locally connected at its apex for every $n\ge2$.

## Proof

Set $p=(0,0)$, $L=(-1,0)$, $R=(1,0)$, $p_j=(0,1/j)$ and $q_j=(0,-1/j)$ for $j\ge1$. Let $L_j=[L,p_j]$, $R_j=[R,q_j]$ be straight closed segments. Define
$$X_L=[L,p]\cup\bigcup_{j\ge1}L_j,\qquad X_R=[R,p]\cup\bigcup_{j\ge1}R_j,\qquad X=X_L\cup X_R.$$
Both fans are compact: the arms converge in Hausdorff distance to their respective limiting segments. Each is arcwise connected since all its segments share a base point. They intersect exactly at p and are proper subcontinua of X. Thus X is planar, decomposable and arcwise connected.

For $n\ge2$, write $q:C_n(X)\to HS_1^n(X)$ for the quotient map and v for its apex. The set
$$\mathcal U=\{A\in C_n(X):\operatorname{diam}(A)<1/2\}$$
is open by continuity of diameter and saturated since it contains every singleton. Hence $q(\mathcal U)$ is an open neighborhood of v.

For fixed j the punctured arms $O_{L,j}=L_j\setminus\{L\}$ and $O_{R,j}=R_j\setminus\{R\}$ are disjoint and open in X, since their complements are compact unions of the other arms and limiting segments. Put
$$\mathcal P_j=\{A\in\mathcal U:A\cap O_{L,j}\ne\varnothing,\ A\cap O_{R,j}\ne\varnothing\}.$$
This is relatively open by the lower Vietoris conditions. It is relatively closed: if $A_k\in\mathcal P_j$ tends to $A\in\mathcal U$, choose points $a_k,b_k$ on the respective punctured arms in $A_k$. A subsequence converges to $a\in A\cap L_j$ and $b\in A\cap R_j$. Neither can be its arm's base, since then their distance would be at least one (the other arm lies in the opposite half-plane), contradicting $\operatorname{diam}(A)<1/2$. Thus $A\in\mathcal P_j$.

Neither arm meets the other, so $\mathcal P_j$ contains no singleton and both it and its complement in $\mathcal U$ are saturated. Consequently $q(\mathcal P_j)$ is clopen in $q(\mathcal U)$ and excludes v.

For $j>4$ the two-point set $A^{(j)}=\{p_j,q_j\}$ belongs to $\mathcal P_j\subset\mathcal U$, and $A^{(j)}\to\{p\}$ in Hausdorff distance. Thus $q(A^{(j)})\to v$. Every neighborhood of v within $q(\mathcal U)$ contains some $q(A^{(j)})$, separated from v by $q(\mathcal P_j)$. No connected subset containing v inside $q(\mathcal U)$ can contain such a point. Hence v has no connected neighborhood there and is not locally connected. This proves the theorem, and the case $n=2,m=1$ answers the original universal question negatively.

## Related Work

Juan Carlos Macías [Theorem 4.1(a), 2008](https://doi.org/10.3336/gm.43.2.14) proves global local-connectedness equivalence for the m=1 quotient, not local connectedness at its apex. Macías–Nadler (2007) concern the unquotiented hyperspaces. The original paper's colocal connectedness theorem concerns connected complements of neighborhoods and is not contradicted. We make no assertion for m>1. Earlier preprint Question 7.5 is credited by the directly accessible 2022 article; the full later publication of that preprint was inaccessible.
