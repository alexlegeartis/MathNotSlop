# Sharp general-position connectivity and colorful Hall thresholds (2014)

## Original questions

For a finite multiset $X\subset\mathbb R^d$, let $G(X)$ be the complex of general-position submultisets, meaning every subset of at most $d+1$ points is affinely independent. Let $\phi(X)$ be its largest face size, and $g_d(k)$ the least threshold on $\phi(X)$ guaranteeing $k$-connectivity. Holmsen, Martínez-Sandoval and Montejano ask:

> A natural problem that arises is to try to determine better (or precise) bounds for the functions $g_d(k)$.

[Original preprint, 2014, §4, p.6](https://arxiv.org/pdf/1412.6639v1#page=6). The same section defines $h_r(k)$ for rank-$r$ matroid uniformity complexes (sets whose subsets of size at most $r$ are independent). Remark 1.2 asks for the precise threshold $f_d(n)$ ensuring a general-position transversal from every family satisfying $\phi(\bigcup_{i\in I}X_i)\ge f_d(|I|)$ for nonempty $I$.

## Theorem

For $d\ge2,k\ge d$, put $B_d(k)=\max_{1\le t\le k+1}t\binom{2k+1-t}{d-1}$. Then
$$d\binom{k+1}{d}+1\le g_d(k)\le h_{d+1}(k)\le B_d(k)+1.$$

Consequently $g_2(k)=h_3(k)=k(k+1)+1$ for $k\ge2$, and the two threshold functions grow as $\Theta_d(k^d)$ for fixed $d$. The exact real-homological threshold equals $d\binom{k+1}{d}+1$ for $k\ge d$. The exact componentwise-sharp admissible colorful profile is $F_d(n)=n$ for $n\le d+1$ and $F_d(n)=d\binom{n-1}{d}+1$ for $n\ge d+2$.

## Lower bound: generic supports and a nonbounding cycle

Put $m=k+1$. Choose $m$ old points $S=\{s_i\}$ in general position in $\mathbb R^d$, and, for every $d$-set $T\subset S$, choose $d$ generic new points $x_{T,j}$ in $\operatorname{aff} T$. Their designated supports are $T$; for old points the support is the corresponding singleton. Let $R$ be all new points. We claim every subset of at most $d$ formal points is independent, and a $d+1$-subset is dependent exactly when every support lies in one $d$-set. If a family of supports admits distinct representatives, specialize each new point to its representative. This gives independent homogeneous vectors and proves the corresponding Gram determinant polynomial is not identically zero. Generic simultaneous nonvanishing is possible. By Hall's theorem a failure of distinct representatives requires a subfamily with fewer support elements than members. If it contains a new point its support union is at least $d$; old singletons alone never fail. Thus the failure occurs just with $d+1$ points sharing a common $d$-set, when they lie in its hyperplane regardless of parameters.

In particular $R$ itself is in general position, since only $d$ new points have a given support. The face $S$ is maximal. Choose distinct cyclic $d$-windows $T_i$ containing $s_i$ and put $y_i=x_{T_i,1}$. The join of pairs $\{s_i,y_i\}$ is a cross-polytope boundary sphere of dimension $k$. It lies in $G(S\cup R)$: a forbidden $d+1$-set would require at most one $y_i$, as their supports are different, plus all $d$ old points of $T_i$, including the paired $s_i$. This is impossible in the join. The mod-two fundamental cycle contains the maximal face $S$, so cannot be a boundary. This gives the lower bound with $|R|=d\binom{k+1}{d}$, and the same representable rank-$(d+1)$ matroid gives it for $h_{d+1}$.

## Sharper upper bound

Use Barmak's theorem ([Farber 2023, Appendix Theorem 4](https://arxiv.org/pdf/2301.07404#page=23)): a complex in which each subcomplex on at most $2s+2$ vertices lies in a closed star is $s$-connected. The anchor may be among those vertices.

Let $K$ be a rank-$(d+1)$ matroid uniformity complex with uniform set $R$, $|R|>B_d(k)$. Given a face $\tau$ avoiding $R$ of size $1\le t\le k+1$, let $L_\tau=\{\sigma\subset R:\tau\cup\sigma\in K\}$ and $q=2(k-t+1)$. For a subcomplex of $L_\tau$ on at most $q$ vertices $A$, a bad anchor $v\in R$ has a witness circuit $C$ of size at most $d+1$ contained in $\tau\cup\sigma\cup\{v\}$ for some face $\sigma\subset A$. It contains $v$ and a member of $\tau$, because $R$ is uniform and $\tau\cup\sigma$ is uniform. If $\operatorname{rank}(\tau\cup A)<d$, its flat contains at most $d-1$ elements of $R$. Otherwise extend $C-\{v\}$ to an independent $d$-subset $D$ of $\tau\cup A$ avoiding $v$. Removing $v$ cannot lower rank, since it is in the closure of $C-\{v\}$. If $j=|D\cap\tau|\ge1$, the rank-$d$ flat of $D$ contains at most $d$ elements of $R$, so at most $j$ outside $D$. Hence Vandermonde's identity bounds the number of bad anchors by
$$\sum_{j=1}^d j\binom tj\binom q{d-j}=t\binom{2k+1-t}{d-1}\le B_d(k).$$

Thus $L_\tau$ is $(k-t)$-connected, with nonemptiness at $t=k+1$. Start with the simplex on $R$ and attach $\tau*L_\tau$ for faces outside $R$ in order of increasing cardinality through size $k+1$. The intersection with the preceding complex is $\partial\tau*L_\tau$ since proper outside faces were attached earlier. It is $(k-1)$-connected by join connectivity (for singleton $\tau$ it is $L_\tau$). Each new piece is contractible, so van Kampen, Mayer–Vietoris and Hurewicz preserve $k$-connectivity. The resulting complex contains the entire $k$-skeleton; adding remaining cells of dimension at least $k+1$ preserves $k$-connectivity. This proves the upper bound. $B_2(k)=k(k+1)$ gives equality. The affine matroid of a sufficiently large general-position subset has full rank, giving the intermediate inequality. No exact higher-dimensional coefficient is claimed.

## Exact real-homological threshold

Identify augmented real chains $U_j$ with the exterior subspace spanned by $e_\sigma$ for allowed $(j+1)$-sets. Denote the corresponding projection by $P_j$, put $w=\sum_{v\in R}e_v$, and let $B_j=(I-P_{j+1})(w\wedge)|_{U_j}$. Contraction $\iota_w$ preserves allowed subfaces, and the full exterior anticommutator is $\iota_w(w\wedge)+(w\wedge)\iota_w=\|w\|^2 I$. The weighted Hodge Laplacian on allowed chains is therefore
$$\mathcal L_j(w)=|R|I-B_j^*B_j.$$

For positive weights the weighted chain complex is conjugate to the ordinary one by multiplication of $e_\sigma$ by $\prod_{v\in\sigma}w_v$. If the Laplacian is positive definite with some zero weights, perturb them by sufficiently small positive values, preserving positivity. Hodge decomposition gives ordinary reduced real homology vanishing.

Put $\ell=\min(d,j+1)$ for $j\ge0$. Every nonzero forbidden row $F$ of $B_j$ has a witness circuit $C$ of size at most $d+1$, and nonzero deletions $v$ must be anchors in $C$. Choose one such deletion $v_0$ and extend $C-\{v_0\}$ by a subset $A\subset F-C$ to an independent $\ell$-subset of the uniform column $F-\{v_0\}$. This defines a rank-$\ell$ flat $H$. For every nonzero deletion $v$, the set $(C-\{v\})\cup A$ is independent of size $\ell$ with the same span, because all circuit deletions span the same flat. And $v\in H$. Assign the row to this $H$. For each flat let $Q_H$ project onto its assigned rows and $T_H$ onto columns containing an independent $\ell$-set spanning $H$. If $w_H=\sum_{v\in R\cap H}e_v$, then $Q_HB_j=Q_H(w_H\wedge)T_H$. Exterior multiplication has norm $\|w_H\|$, and $|R\cap H|\le\ell$. Consequently
$$\|Q_H B_jc\|^2\le\ell\|T_Hc\|^2.$$
Each uniform $(j+1)$-set spans exactly $\binom{j+1}{\ell}$ distinct rank-$\ell$ flats by its $\ell$-subsets (two distinct subsets spanning the same flat would give a dependent $(\ell+1)$-set). Summing over the disjoint row groups gives $\|B_j\|^2\le\ell\binom{j+1}{\ell}$.

If $|R|>d\binom{k+1}{d}$ with $k\ge d$, the Laplacian is positive definite in every degree $0\le j\le k$; reduced degree $-1$ is automatic. For $k<d$ it suffices to have $|R|\ge k+2$. The oriented cross-polytope cycle of the lower construction gives nonzero real homology at the lower threshold. Hence the real-homological threshold is exact in all dimensions. It gives no assertion about integral torsion or higher-dimensional homotopy connectivity.

## Exact colorful profile in all dimensions

The homological colorful Hall theorem (Meshulam and Kalai–Meshulam, cited in the original v1 Proposition 2.3 and Lew Proposition 4.8) gives a colorful simplex when each induced complex on a nonempty union of $a$ colors has vanishing reduced real homology through $a-2$. Give repeated occurrences distinct parallel matroid elements. The upper bound above proves this condition when the union contains a uniform set of size $F_d(a)$, including low degrees for $a\le d+1$. The row proof applies to restrictions inside the ambient matroid without needing full restriction rank.

For $n\ge d+2$, use $S=\{s_1,\ldots,s_{n-1}\}$ and the generic construction in dimension $d$ with $d$ new points per $d$-set. For $i<n$ take $X_i=\{s_i\}\cup\{x_{T,j}:T\subset\{s_1,\ldots,s_{i-1}\}\}$; let $X_n=R$. Any general-position transversal must choose $s_i$ inductively because every alternative uses earlier selected support points. Every final choice is blocked. A proper union of $a$ classes with largest index $i<n$ contains $a$ distinct old points if $a\le d+1$ and otherwise contains a GP subset $X_i$ of size $d\binom{i-1}{d}+1\ge F_d(a)$. If it contains $X_n$ and $a<n$, the uniform set $R$ meets the same threshold. The full union contains $R$ with $F_d(n)-1$ points. In fact no larger uniform subset exists: if it selects $b$ old points, each support hyperplane permits at most $d$ total selections, losing at least $b\binom{n-2}{d-1}$ new points, at least $b$. Hence decreasing the full threshold while retaining all smaller thresholds fails. For $n\le d+1$ the known value for point sets $n$ follows from matroid intersection and repeated identical sets of $n-1$ points; for loopless matroid color classes this remains sufficient, but full-rank partitions need not make small-size lower bounds sharp. The large-size construction gives a rank-$(d+1)$ represented matroid by tagging parallel copies. For $d=1$ the classical Hall theorem gives the result. This proves admissibility and componentwise sharpness of the profile: no coordinate can decrease while all other thresholds are at most the displayed sequence. No claim is made about incomparable profiles increasing preceding thresholds.

## Related Work

The [revised preprint v3, §1.2](https://arxiv.org/pdf/1412.6639v3#page=3) already uses one generic point per hyperplane with singleton colors to refute the linear Hall condition. The present construction uses $d$ per hyperplane, nested classes and a nonbounding cycle. The [original theorem](https://arxiv.org/abs/1412.6639v1) gives $d\binom{2k+2}{d}+1$, and identifies $g_2(2)=h_3(2)=7$. Barmak's [conicity theorem](https://arxiv.org/pdf/2301.07404#page=23) is prior topological input. Lew's [spectral gap and fractional Hall theorem](https://arxiv.org/abs/1706.00358) establishes real cohomology and fractional transversal conditions; Theorem 1.10 gives a sufficient bound $d\sum_{r=1}^d r\binom{n-1}{r}+1$ for $n\ge d+2$. The flat-row estimate determines the exact real-homological threshold and sharp colorful profile, not a fractional theorem. Searches through December 2026 including Left to Solve found no exact match; this does not establish priority by itself.

## AI Usage

OpenAI Dot developed the generic-support construction, anchor-link filtration weighted exterior Laplacian, and nested colorful obstruction.

## AI Reviewers

OpenAI Dot independently checked the original statements, genericity via Hall representatives, the nonbounding cycle, rank-deficient cases, conicity theorem and attachments, the weighted chain identity and flat-row operator bound, and each colorful union bound. No human peer review or Lean formalization is claimed.
