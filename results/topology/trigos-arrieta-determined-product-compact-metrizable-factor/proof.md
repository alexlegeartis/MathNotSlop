# Determination can fail in a product with the circle (2006)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## The question

For a Hausdorff abelian topological group $H$, let $\widehat H$ denote its continuous character group into $\mathbb T=\mathbb R/\mathbb Z$, with the compact-open topology. A dense subgroup $A\subset H$ determines $H$ when the restriction $\widehat H\to\widehat A$ is a topological isomorphism. The group $H$ is determined when every dense subgroup determines it. Trigos-Arrieta's wording uses topological isomorphism of the duals; our counterexample has nonisomorphic dual topologies even in that weaker sense.

Comfort, Raczkowski and Trigos-Arrieta posed the broad product and square questions in [Question 7.8, p. 33, Prague 2001 proceedings, published 2002](https://ftp.gwdg.de/pub/misc/EMIS/proceedings/TopoSym2001/04.pdf#page=11) and in [their 2004 paper, p. 529](https://dml.cz/bitstream/handle/10338.dmlcz/127907/CzechMathJ_54-2004-2_22.pdf#page=23). Trigos-Arrieta repeated the product question in [Question 9, p. 393, the 2006 Spring Topology and Dynamical Systems Conference problems, published 2007](http://topology.nipissingu.ca/tp/reprints/v31/tp31132.pdf#page=16), explicitly identifying the case where one factor is compact and metrizable as unknown.

[MacIver's 29 December 2026 result](https://github.com/DRMacIver/topology-by-example/pull/2390) provides a determined countable precompact abelian group whose square is not determined, answering the general product and square questions. We address the specific compact-metrizable-factor case with a different construction.

## Theorem

Fix $0<p<1$ and let $E=L^p([0,1];\mathbb R)$ with metric $d(f,g)=\int_0^1 |f-g|^p$. Write $I=\{0,1\}^{\mathbb N}$ and $G=E^I$ with the product topology. Then $G$ and $\mathbb T$ are determined, but $G\times\mathbb T$ is not determined. In fact, $G\times\mathbb T$ has a countable dense free abelian subgroup all of whose compact subsets are finite.

## Proof

### 1. The factors are determined

For a continuous character $\chi:E\to\mathbb T$, restriction to any real line has the form $\chi(tf)=ta(f)\pmod{\mathbb Z}$ for a unique real $a(f)$. Uniqueness gives real linearity of $a$. With $\|f\|_p=(\int|f|^p)^{1/p}$, continuity of $\chi$ gives $\delta>0$ such that $\|f\|_p<\delta$ implies $\chi(f)\in(-1/4,1/4)\pmod{\mathbb Z}$. For such $f$ the same bound applies to $tf$ throughout $|t|\le1$. Thus $|a(f)|<1/4$ (otherwise some $t$ would have $ta(f)=\pm1/4$). Homogeneity gives $|a(f)|\le C\|f\|_p$ for a constant $C$.

The nonatomic measure with density $|f|^p$ has a partition into $m$ equal-mass measurable pieces. Decompose $f$ as their restrictions $f_j$; each satisfies $\|f_j\|_p=m^{-1/p}\|f\|_p$. Hence

$$
|a(f)|\le C m^{1-1/p}\|f\|_p\longrightarrow0 .
$$

Every character of $E$ is trivial. This is the classical minimally almost periodic property of this vector group.

Each continuous homomorphism from a dense subgroup into the complete circle group extends uniquely to the ambient Hausdorff abelian group: it is uniformly continuous, so limits on approximating nets exist independently of the net and define a continuous homomorphism. A character of $G$ vanishes on every coordinate axis, hence on the dense finite-support direct sum, and therefore on $G$. The extension property then implies that every dense subgroup has trivial character group. Thus $G$ is determined.

For any dense subgroup $A\subset\mathbb T$, choose $a_k\in A\cap(1/(4k),3/(4k))$ for every positive integer $k$, with intervals interpreted modulo $\mathbb Z$. The set $\{0\}\cup\{a_k:k\ge1\}$ is compact in $A$ since $a_k\to0$. Every nonzero integer character $x\mapsto kx\pmod{\mathbb Z}$ sends $a_{|k|}$ outside $(-1/4,1/4)\pmod{\mathbb Z}$. Thus $\widehat A$ is discrete, and extension identifies its abstract group with $\mathbb Z$. The same holds for $\widehat{\mathbb T}$. Consequently $\mathbb T$ is determined, also a special case of the Außenhofer–Chasco metrizability theorem.

### 2. A repeated-witness dense generating family

Let $F=\bigoplus_{n\ge1}\mathbb Z e_n$ be free abelian on countably many generators. We construct homomorphisms $\phi_t:F\to E$ for $t\in I$ and $\psi:F\to\mathbb T$, and use their joint map

$$
\Phi(h)=((\phi_t(h))_{t\in I},\psi(h)).
$$

Fix countable dense subsets $Q\subset E$ and $R\subset\mathbb T$; rational step functions supply $Q$. Enumerate the countably many triples $(m,b,c)$ with $m\ge1$, $b:\{0,1\}^m\to Q$, and $c\in R$, by $j\ge1$. Partition the positive integers into $A_j=\{n:v_2(n)=j-1\}$, each with asymptotic density $2^{-j}$. On $n\in A_j$, using the $j$-th triple, set $u_{t,n}=b(t|_m)$ and $v_n=c$, where $t|_m$ is the length-$m$ prefix.

For distinct coordinates $t_1,\ldots,t_r$, nonempty open $U_i\subset E$ and $V\subset\mathbb T$, choose $m$ large enough for distinct prefixes and a triple specifying values in $U_i$ and $V$. The entire corresponding $A_j$ consists of indices with $u_{t_i,n}\in U_i$ and $v_n\in V$. In particular the set of witnesses has positive lower asymptotic density. This is a repeated-witness form of the classical Hewitt–Marczewski–Pondiczery construction.

Fix $\psi(e_n)=v_n$. At each coordinate $t$, we will set $\phi_t(e_n)=u_{t,n}$ except on a set $M_t$ of asymptotic density zero.

### 3. Excluding convergence of every injective sequence in $F$

There are exactly $\mathfrak c=|I|$ injective sequences in the countable set $F$. Assign each one to a distinct coordinate $t$. We arrange that for its assigned sequence $(h_j)$, the values $\phi_t(h_j)$ do not tend to zero.

Write $\operatorname{supp}(h)$ for the indices with nonzero coefficient in $h$.

If the union $B=\bigcup_j\operatorname{supp}(h_j)$ is finite, choose mutually disjoint measurable sets of positive measure $S_n\subset[0,1]$, $n\in B$, and replace $\phi_t(e_n)$ by $\mathbf1_{S_n}$ for $n\in B$. For any nonzero integer combination of these functions, the $p$-th power of its quasi-norm is at least $\min_{n\in B}|S_n|>0$. There is at most one zero term of the injective sequence. The images therefore do not converge to zero. Here $M_t=B$ is finite.

Otherwise the union of supports of each tail is infinite. Recursively select a subsequence $h_{j_k}$ and strictly increasing indices $n_k\ge k^2$ satisfying

$$
n_k\in\operatorname{supp}(h_{j_k})\setminus
\bigcup_{i<k}\operatorname{supp}(h_{j_i}).
$$

This selection is possible because only finitely many earlier supports and indices are excluded at each stage. At stage $k$, keep the previous assignments, use the baseline on still unmodified indices other than $n_k$, and solve for $\phi_t(e_{n_k})$ so that $\phi_t(h_{j_k})=z$ for a fixed nonzero $z\in E$. This one linear equation is solvable because the coefficient of $e_{n_k}$ in $h_{j_k}$ is nonzero, and $E$ is a real vector space. No later modification changes the equation: every later modified index is outside the support of $h_{j_k}$. The selected subsequence has constant nonzero image. The modified set $M_t=\{n_k:k\ge1\}$ has density zero since it contains at most $\lfloor\sqrt N\rfloor$ indices up to $N$.

Use baseline values at any unassigned coordinates. All prescribed basis values now define the desired homomorphisms.

### 4. Density, injectivity and compact subsets

The image $D=\Phi(F)$ is dense: for each finite cylinder, its baseline witness set has positive lower density and the finitely many modified sets have union of zero density, so a generator witnessing that cylinder is unchanged in every specified coordinate.

If $\Phi(h)=0$ for a nonzero $h\in F$, the distinct sequence $(jh)_{j\ge1}$ maps to zero, contradicting our assignment of a coordinate excluding convergence to zero for that sequence. Thus $\Phi$ is injective. For any sequence of distinct points of $D$, its preimages form an injective sequence in $F$; the assigned coordinate rules out convergence to zero. Translation excludes convergence to any point of $D$.

Suppose $K\subset D$ were infinite and compact. It would be a countable compact Hausdorff space having a nonisolated point $x$. Enumerate $K\setminus\{x\}$. Regularity gives nested closed neighborhoods of $x$ successively omitting each enumerated point, with intersection $\{x\}$. They form a countable local base: if none were contained in an open neighborhood $U$ of $x$, their intersections with $K\setminus U$ would have a nonempty intersection by compactness. Each neighborhood of a nonisolated point is infinite, so choosing distinct points successively yields a sequence tending to $x$, a contradiction. Thus every compact subset of $D$ is finite.

### 5. The duals are not topologically isomorphic

Every character of $G\times\mathbb T$ factors through $\mathbb T$, hence has the form $(g,x)\mapsto kx\pmod{\mathbb Z}$, $k\in\mathbb Z$. Its dual is discrete, using the compact test set $\{0\}\times\mathbb T$. By extension the abstract dual of $D$ is also the group of restrictions of these same characters.

A compact-open neighborhood of the trivial character in $\widehat D$ can impose only finitely many tests, since every compact subset is finite. For any such finite collection of circle values $y_1,\ldots,y_s$ and $\varepsilon>0$, choose an integer $M$ with $1/M<\varepsilon$. Partition $[0,1)^s$ into $M^s$ cubes of side $1/M$ and compare the $M^s+1$ points $(jy_1,\ldots,jy_s)$ modulo $\mathbb Z^s$, $0\le j\le M^s$. Two lie in the same cube. Their positive index difference $k$ has $|ky_i|_{\mathbb T}<\varepsilon$ for all $i$. The corresponding character is nonzero, since the circle projection of $D$ is dense.

Every neighborhood of the trivial character in $\widehat D$ thus contains a nonzero character. Its dual is nondiscrete, unlike the discrete ambient dual. This proves the theorem. $\square$

## Relation to earlier results

The theorem answers one explicitly stated residual of Trigos-Arrieta's Question 9: the compact-metrizable-factor case. It simultaneously answers the two less restrictive nested cases, not as separate questions. The previously resolved broad product and square questions of Comfort–Raczkowski–Trigos-Arrieta are credited to [MacIver's counterexample](https://topologybyexample.com/problems/tbe-op-1963.html) with equal countable precompact factors.

The present factor $G$ is minimally almost periodic and nonprecompact, so the result does not settle the narrower circle-times-specific-precompact-group question in [Chasco–Domínguez–Trigos-Arrieta (2011), Question 1 following Example 16](https://caminos.udc.es/gmni/pdf/2011/some_cases_of_preservation_of_the_pontryagin_dual_by_taking_dense_subgroups.pdf). Two compact determined factors must be metrizable, by [Hernández–Macario–Trigos-Arrieta (2008), Corollary 5.11](https://doi.org/10.1016/j.jmaa.2008.07.065); their product would necessarily be determined.

The 2011 paper's Lemma 13 uses sparse coordinate assignments in compact products to control countable subgroups; its Lemma 7, Corollary 8 and Theorem 9 concern products of individually determining subgroups, a discrete factor and torsion groups with disjoint prime supports. [Dijkstra–van Mill (1996), Theorem 3](https://staff.fnwi.uva.nl/j.vanmill/papers/papers1996/DijkstraMill_1-3-1996.pdf#page=3) gives related dense subgroup constructions for bounded finite-exponent abelian groups. [Gryzlov (2018)](https://doi.org/10.1016/j.topol.2018.09.003) and [Gryzlov–Golovastov–Bastrykov (2023)](https://doi.org/10.35634/vm230402) obtain related dense sets, not necessarily subgroups. The construction here uses the real vector structure in the nonprecompact factor to exclude convergence under integer linear combinations, and sparse changes to retain density with the circle coordinate. For related classical determination and trivial-dual results see [Hernández–Remus–Trigos-Arrieta (2019), Section 8](https://doi.org/10.1016/j.topol.2019.02.018), [Dikranjan (2019), Sections 6.2 and 7.4](https://doi.org/10.1016/j.topol.2019.02.017) and [Dikranjan–Shakhmatov (2010)](https://arxiv.org/abs/0807.3846).

## AI Usage

OpenAI Dot developed the sparse-coordinate construction and compact-open dual argument.

## AI Reviewers

Two separate OpenAI Dot agents independently checked the exact historical question, complete proof and related earlier results. The second review was conducted without access to the first review.
