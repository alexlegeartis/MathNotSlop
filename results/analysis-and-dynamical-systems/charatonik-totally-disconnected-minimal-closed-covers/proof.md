# Totally disconnected minimal closed covers characterize finite graphs (1995–2000)

Alexey Kravatskiy

Research led by OpenAI Dot.

## Historical question and result

A continuum here is a nonempty compact connected metric space. For any compact metric space $H$, $C(H)$ denotes the space of its nonempty compact connected subsets, including singletons, with Hausdorff metric $d_{\mathrm H}$. A minimal closed cover of $X$ is a closed subfamily $\mathcal A\subset C(X)$ consisting of proper nondegenerate subcontinua, with union $X$, such that no proper closed subfamily covers $X$.

[Macías, *Coverings of continua* (1995), p. 204](https://topology.nipissingu.ca/tp/reprints/v20/tp20012.pdf#page=15) asked whether hereditary local connectedness is equivalent to total disconnectedness of every minimal closed cover. [Charatonik and Charatonik (2000), Example 5, pp. 115–116](https://topology.nipissingu.ca/tp/reprints/v25/tp25108.pdf#page=4) disproved sufficiency. Their remaining [Questions 6 and 8, p. 116](https://topology.nipissingu.ca/tp/reprints/v25/tp25108.pdf#page=5) ask whether the total-disconnectedness property implies hereditary local connectedness, and how to characterize the continua (in particular dendrites) with the property. [Charatonik (2000), Problem 17(b), p. 464](https://topology.nipissingu.ca/tp/reprints/v25/tp25225.pdf#page=9) repeats the latter question.

**Theorem.** If $X$ admits an infinite minimal closed cover, then it admits a minimal closed cover containing an embedded order arc in $C(X)$, that is, a nondegenerate arc of subcontinua strictly ordered by inclusion.

**Corollary.** For a nondegenerate compact metric continuum $X$, the following are equivalent:

1. $X$ is a finite graph.
2. Every minimal closed cover is finite.
3. Every minimal closed cover is countable.
4. Every minimal closed cover is totally disconnected.
5. No minimal closed cover contains an arc.

The conclusion in the theorem concerns an arc in the family of cover members, not an arc contained in the individual members.

## 1. Two hyperspace facts

**Lemma 1 (generic continuity).** For any nonempty compact metric space $H$, not necessarily connected, define $F(p)=\{K\in C(H):p\in K\}$. There is a dense $G_\delta$ set of $p\in H$ such that, for every $K\in F(p)$ and $\varepsilon>0$, each $q\in H$ sufficiently close to $p$ lies in a continuum $L\in C(H)$ satisfying $d_{\mathrm H}(L,K)<\varepsilon$.

**Proof.** The hyperspace $C(H)$ is compact because the nonempty compact subsets of $H$ form a compact Hausdorff-metric space and connectedness is closed under Hausdorff convergence. Each $F(p)$ is nonempty compact, and its graph is closed. For any fixed $A\in C(H)$, define the distance-to-fiber function


$$
g_A(p)=\min_{K\in F(p)}d_{\mathrm H}(A,K).
$$


It is lower semicontinuous: along a subsequence realizing the limit inferior, take a convergent subsequence of minimizing continua and use the closed graph property. A bounded lower semicontinuous real function on a metric space is Baire class one. By the Baire category theorem, its continuity points form a dense $G_\delta$ in $H$. Intersect these sets for a countable dense collection of $A$ in $C(H)$. If $p$ belongs to this intersection, then $q\to p$ implies $g_A(q)\to g_A(p)$ uniformly over $A$, using the 1-Lipschitz dependence on $A$ and a finite net in compact $C(H)$. The Hausdorff distance between nonempty compact subsets equals the supremum of differences of their distance functions. Thus $F(q)\to F(p)$ in the Hausdorff metric on compact subsets of $C(H)$, giving the assertion. This is the residual Kelley-point argument of Wardle (1977), Theorem 2.3, quoted in [Charatonik and Charatonik (2000), Theorem 36, p. 129](https://dml.cz/bitstream/handle/10338.dmlcz/119146/CommentatMathUnivCarolRetro_41-2000-1_11.pdf#page=8); see also [Kato (1991), p. 1145 and Theorem 2.2](https://doi.org/10.1090/S0002-9939-1991-1073527-4). The argument works for disconnected compact $H$ as well.

Fix a Whitney map $\mu:C(X)\to[0,\infty)$, continuous, zero on singletons and strictly increasing under proper inclusion. For instance, for a dense sequence $z_j$ in $X$ use the uniformly convergent sum


$$
\mu(K)=\sum_{j\ge1}2^{-j}
\big(\max_{x\in K}d(z_j,x)-\min_{x\in K}d(z_j,x)\big).
$$


Under inclusion each summand is nondecreasing. Proper inclusion decreases the minimum distance strictly for some $z_j$ sufficiently near a new point, so the sum increases strictly.

**Lemma 2 (order arcs).** For comparable distinct continua $E\subsetneq D$ in $X$, there is a continuous increasing inclusion chain $J:[\mu(E),\mu(D)]\to C(D)$ with endpoints $E,D$ and $\mu(J(t))=t$. Over a common Whitney interval these maps are equicontinuous, uniformly in $E,D$.

**Proof.** Take a maximal inclusion chain between $E,D$. Its Hausdorff closure remains a chain, hence it is compact by maximality. The Whitney map is injective on the chain. A gap of its compact Whitney image would give consecutive members $P\subsetneq Q$. Take a point $x\in Q\setminus P$, and $0<r<\operatorname{dist}(x,P)$. The component of the closed $r$-neighborhood of $P$ in $Q$ containing $P$ meets its relative boundary by the standard boundary-bumping theorem. It is an intermediate continuum, strictly larger than $P$ and smaller than $Q$. This contradicts maximality. The Whitney map is therefore a homeomorphism of the chain onto the interval, giving $J$. For any $\varepsilon>0$, the compact set of pairs $P\subseteq Q$ in $C(X)$ with $d_{\mathrm H}(P,Q)\ge\varepsilon$, if nonempty, has a strictly positive minimum of $\mu(Q)-\mu(P)$. This yields a common continuity modulus for such chains. The order-arc existence theorem is classical (Nadler, *Hyperspaces of Sets*, 1978, (1.15); Macías, pp. 201, 203).

## 2. Private regions from the infinite cover

Let $\mathcal A$ be an infinite minimal closed cover. Choose distinct members tending to a limit $A_\infty\in\mathcal A$. All its members, including $A_\infty$, are proper nondegenerate continua. After passing to a subsequence, choose nonempty relatively open neighborhoods $U_n\subseteq\mathcal A$ of these members with closures pairwise disjoint, avoiding $A_\infty$, and $\sup_{B\in\overline{U_n}}d_{\mathrm H}(B,A_\infty)\to0$. For example choose centers at successively geometrically decreasing distances from $A_\infty$, then small disjoint relative balls. Set


$$
V_n=X\setminus\bigcup(\mathcal A\setminus U_n),\qquad
H_n=\bigcup\overline{U_n}.
$$


Unions of compact subfamilies of $C(X)$ are compact by compactness of the incidence relation. Hence $V_n$ is open and, by minimality, nonempty. The full cover property gives $V_n\subseteq H_n$. We have


$$
V_n\cap H_m=\varnothing\quad(m\ne n),\qquad V_n\cap A_\infty=\varnothing.
$$


We do not need $H_n$ to be connected or mutually disjoint. Since $H_n\to A_\infty$ in Hausdorff distance, discard finitely many indices so that all $H_n$ omit a fixed point of $X$ in a neighborhood disjoint from $A_\infty$.

## 3. A limiting order arc

Choose $0<a<b<\mu(A_\infty)$ and then $\delta>0$ smaller than $\operatorname{diam}(A_\infty)/3$ such that any continuum of diameter at most $2\delta$ has Whitney value less than $a$. This follows by compactness and zero Whitney value on singletons. Discard finitely many indices so that every $B\in\overline{U_n}$ has $\mu(B)>b$ and $\operatorname{diam}(B)>\delta$.

Choose $p_n\in V_n$ satisfying Lemma 1 for $H_n$, possible since $V_n$ is nonempty relatively open in $H_n$. Choose $B_n\in U_n$ containing $p_n$, possible by the definition of $V_n$ and the cover. Put


$$
M_n=\bigcup\{K\in C(H_n):p_n\in K,\ \operatorname{diam}(K)\le\delta\}.
$$


The family is compact and all its members contain $p_n$, so its union is a continuum. It is contained in the closed $\delta$-ball about $p_n$, so $\mu(M_n)<a$. Meanwhile $M_n\cup B_n$ is a continuum in $H_n$ with Whitney value greater than $b$. Lemma 2 gives order arcs $J_n:[a,b]\to C(H_n)$ with $\mu(J_n(t))=t$ and $M_n\subseteq J_n(t)$.

By their common modulus of continuity and compactness of $C(X)$, take a uniformly convergent subsequence $J_n\to J$ and relabel. Inclusion is closed under limits, so $J$ is increasing, $\mu(J(t))=t$, and $J(t)\subseteq A_\infty$. Thus $J$ is an embedded order arc. Choose $t_n\in[a,b]$ such that every point of the interval is a subsequential limit of $t_n$ along indices tending to infinity. Write $C_n=J_n(t_n)$.

## 4. Local covers near prescribed members

Since $\mu(C_n)\ge a$, the diameters of $C_n$ have a positive uniform lower bound by compactness. Choose $\varepsilon_n>0$ tending to zero, small enough that all continua within Hausdorff distance $\varepsilon_n$ of $C_n$ still have a positive uniform lower diameter bound.

For each $n$, choose $\eta_n>0$ satisfying both properties:

(i) If $q\in H_n$ and $d(p_n,q)<\eta_n$, some $L\in C(H_n)$ through $q$ has $d_{\mathrm H}(L,C_n)<\varepsilon_n/2$.

(ii) Every $K\in C(H_n)$ with diameter $\delta$ and $\operatorname{dist}(p_n,K)<\eta_n$ is contained in the $\varepsilon_n/2$-neighborhood of $M_n$.

Property (i) follows from Lemma 1 since $p_n\in C_n$. If (ii) fails for every $\eta_n>0$, take a sequence of diameter-$\delta$ continua approaching $p_n$, with witness points at distance at least $\varepsilon_n/2$ from $M_n$. Hausdorff and point limits yield a diameter-$\delta$ continuum containing $p_n$, hence contained in $M_n$, with a witness point outside the neighborhood, a contradiction.

Define


$$
\begin{split}
\mathcal D_n={}&\{K\in C(H_n):\operatorname{diam}(K)=\delta,\ 
                          \operatorname{dist}(p_n,K)\ge\eta_n\}\\
&{}\cup\{L\in C(H_n):d_{\mathrm H}(L,C_n)\le\varepsilon_n\}.
\end{split}
$$


This family is compact, all members are proper in $X$, and their diameters are uniformly bounded below in $n$. Any member through $p_n$ belongs to the second subfamily.

To see that $\mathcal D_n$ covers $H_n$, take $x\in H_n$ and $B\in\overline{U_n}$ through $x$. The order arc from $\{x\}$ to $B$ and continuity of diameter give a subcontinuum $K\subseteq B$ containing $x$ of diameter $\delta$. If $\operatorname{dist}(p_n,K)\ge\eta_n$, then $K$ belongs to the first subfamily. Otherwise take $q\in K$ within $\eta_n$ of $p_n$, and by (i) a continuum $L$ through $q$ within $\varepsilon_n/2$ of $C_n$. Then $K\cup L\in C(H_n)$ contains $x$. By (ii) and $M_n\subseteq C_n$, every point of $K$ lies within $\varepsilon_n/2$ of $C_n$, while $L$ provides the reverse approximation. Thus $d_{\mathrm H}(K\cup L,C_n)\le\varepsilon_n/2$, placing the union in the second subfamily.

## 5. A minimal cover containing the arc

Set


$$
\mathcal D=\overline{(\mathcal A\setminus\bigcup_nU_n)\cup
                         \bigcup_n\mathcal D_n}^{\,C(X)}.
$$


It is a compact cover of $X$: all removed members are covered by the corresponding local families. The residual original compact family and each individual $\mathcal D_n$ contain only proper nondegenerate continua. Any other member of the closure is a limit of continua from $\mathcal D_{n_j}$ with $n_j\to\infty$. Its diameter is positive by the uniform bound, and it lies in $A_\infty$ because $H_n\to A_\infty$; it too is proper.

By [Macías (1995), Theorem 3, p. 195](https://topology.nipissingu.ca/tp/reprints/v20/tp20012.pdf#page=6), choose a minimal closed subcover $\mathcal E\subseteq\mathcal D$. Alternatively, an intersection of a decreasing chain of compact covers is a compact cover by the finite intersection property at each fixed $x\in X$, permitting Zorn's lemma.

For each $n$, neither the residual original family nor any $\mathcal D_m$ with $m\ne n$ contains a member covering $p_n$; the new limits are subsets of $A_\infty$ and avoid $p_n$ as well. Hence $\mathcal E$ contains a member $E_n\in\mathcal D_n$ through $p_n$ and $d_{\mathrm H}(E_n,C_n)\le\varepsilon_n$. For any $t\in[a,b]$, take $n_j\to\infty$ with $t_{n_j}\to t$. Uniform convergence $J_n\to J$ gives $C_{n_j}=J_{n_j}(t_{n_j})\to J(t)$, so $E_{n_j}\to J(t)$. Since $\mathcal E$ is closed, $J(t)\in\mathcal E$ for each $t$. The nondegenerate order arc $J([a,b])$ is therefore contained in $\mathcal E$. This proves the theorem.

## 6. Consequences and attribution

The equivalence of (1) and (2) is [Macías (1995), Theorem 5, p. 198](https://topology.nipissingu.ca/tp/reprints/v20/tp20012.pdf#page=9). Implications (2) to (3) to (4) to (5) are immediate (a connected metric subset containing two distinct points has an uncountable distance image). The theorem shows (5) implies (2). Thus every continuum in Question 8 is a finite graph, and conversely. For dendrites the answer is precisely finite trees. Since finite graphs are hereditarily locally connected, Question 6 has an affirmative answer. If finite graphs are defined to exclude a singleton, add the singleton as the vacuous exceptional case.

Macías's earlier arguments used private regions and Whitney levels (Theorems 6–7). A dense set of size values alone need not force a connected subset. Here local Kelley continuity forces approximation to the entire limiting order arc. Wardle's generic continuity, Kato's related multifunction and Whitney continuity results, and Nadler's order-arc theorem are credited as prior. Example 5 of Charatonik and Charatonik already settles the other direction of the 1995 equivalence; the [preceding note on countability and hereditary local connectedness](https://github.com/alexlegeartis/MathNotSlop/blob/ff5983299d1137c3611491895d60bd3faf8cd0e5/results/analysis-and-dynamical-systems/charatonik-minimal-closed-covers-graphs/README.md) addresses distinct clauses of the source. The full unrestricted characterization, together with the linked Question 6 implication, is the one residual result here.

## AI Reviewers

The note was independently reviewed.
