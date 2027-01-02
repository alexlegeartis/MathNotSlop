Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 873

# Convergent sequences of rationals and irrationals (2015)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First version dated 23 December 2026; revised 2 January 2027.

## Abstract
We prove that the Vietoris hyperspaces of nontrivial convergent sequences in the rationals and in the irrationals are not homeomorphic, answering Question 1.3 of García-Ferreira and Ortiz-Castillo (2015). More generally, the infinite compact subsets of the finite-support Cantor model of the rationals with at most $n$ accumulation points form a $D_{2n}(\Pi^0_3)$-complete set for every $n\ge1$. This gives sharpness of the difference bounds of Banakh, Krupski and Omiljanowski and separates the rational levels. Their irrational classification is already known. The same sharp bound holds for every $F_\sigma$ non-$G_\delta$ subset of a Polish space.

Write $\mathcal K(Z)$ for the Vietoris space of nonempty compact subsets of a metrizable space $Z$. For $F\subset Z$ and an integer $n\ge1$, let

$$
\mathcal A_n(F)=\{K\in\mathcal K(Z):K\subset F,\ K\text{ infinite},\ |K'|\le n\},
$$

where $K'$ is the accumulation set of $K$. The ambient $Z$ is understood when discussing Borel complexity. Every infinite compact set in a Hausdorff space has an accumulation point, and a finite set has none; the condition is therefore equivalent to $1\le |K'|\le n$. In a metric space $F$, the intrinsic $\mathcal A_1(F)$ consists of the nontrivial convergent sequences together with their limits, denoted by $S_c(F)$. García-Ferreira and Ortiz-Castillo [2, Question 1.3, p. 797] ask whether $S_c(\mathbb Q)$ and $S_c(\mathbb I)$, with $\mathbb I=\mathbb R\setminus\mathbb Q$, are homeomorphic.

Put $C=2^{\mathbb N}$ and $\mathrm{Fin}=\{x\in C:x\text{ has finite support}\}$. For an increasing chain of $\Pi^0_3$ sets $U_0,\ldots,U_{2n-1}$, the set

$$
\bigcup_{j<n}(U_{2j+1}\setminus U_{2j})
$$

belongs to the difference class $D_{2n}(\Pi^0_3)$; all sets of this form comprise that class. Completeness means membership in the class and continuous reducibility of every member of that class on any zero-dimensional Polish source. Banakh, Krupski and Omiljanowski (BKO) [1, Theorem 2.1(6)] proved the upper bound. Their paragraph immediately following Corollary 3.8, p. 10 of the 2021 version, reduces the original comparison to the absolute $F_{\sigma\delta}$ status of $\mathcal A_1(\mathbb Q)$, leaving that status open.

**Theorem 1.** For every finite $n\ge1$, $\mathcal A_n(\mathrm{Fin})$ is $D_{2n}(\Pi^0_3)$-complete in $\mathcal K(C)$, and is not $\Pi^0_3$ there. In particular,

$$
S_c(\mathbb Q)\not\cong S_c(\mathbb I)
 \quad\text{and}\quad
 \mathcal A_n(\mathbb Q)\not\cong\mathcal A_m(\mathbb Q)\quad(n<m).
$$

The corresponding irrational spaces are all homeomorphic to $\mathbb Q^{\mathbb N}$, by the earlier classification of BKO. If $F$ is $F_\sigma$ but not $G_\delta$ in a Polish space $Z$, then $\mathcal A_n(F)$ is $D_{2n}(\Pi^0_3)$-complete in $\mathcal K(Z)$ for every $n\ge1$.

The construction encodes arbitrary $\Sigma^0_3$ conditions into the rationality of a moving limit point and into the number of optional limit points. We give one continuous reduction for each finite difference level.

**Proof.**
### Two codes for a $\Sigma^0_3$ set

Let $Y$ be zero-dimensional Polish, and $V=\bigcup_i G_i$, with $G_i=\bigcap_k O_{ik}$ a $G_\delta$. Replace the open factors $O_{ik}$ by their successive finite intersections, so that they decrease. Every open subset of $Y$ has a countable clopen cover by a clopen basis and Lindelöf's theorem. By subtracting earlier terms, we may make the cover disjoint. A finite cover or partition is indexed by $\mathbb N$ by padding it with empty clopen pieces; the empty set itself is allowed.

First, the complement of $G_i$ admits a partition by countably many closed sets $M_{ik}$. Indeed, specify the first open factor $O_{ij}$ that fails, and partition the open intersection of all previous factors by disjoint clopen pieces. Intersect each such piece with the closed complement of $O_{ij}$. Encode the index of the factor and the piece by $k$. Then $y\notin G_i$ if and only if exactly one $k$ satisfies $y\in M_{ik}$.

Enumerate the countably infinite set of row labels $r=(m,(k_i)_{i<m})$ by $\mathbb N$. For each row let

$$
M_r=\bigcap_{i<m} M_{ik_i},
$$

including $Y$ when $m=0$. Each $M_r$ is closed. Cover its complement with countably many clopen sets, and define the corresponding binary row of the array $x(y)$ to be their indicator sequence. All bits are continuous. Row $r$ is empty if and only if $y\in M_r$. For each $m$ precisely one row with tuple length $m$ is empty if $y$ belongs to none of $G_0,\ldots,G_{m-1}$, otherwise none. Hence $x(y)$ has finitely many empty rows if and only if $y\in V$. The finite-empty-row condition itself is $\Sigma^0_3$, since it says $\exists M\ \forall r\ge M\ \exists k\ (x_{rk}=1)$.

Second, put $H_r=M_r\cap G_m$. These are pairwise disjoint $G_\delta$ sets with union $V$: take the first true $G_m$ and the unique closed-piece label for each predecessor. For each $H_r$ choose decreasing open factors $T_j$ whose intersection is $H_r$, and partition each $T_j$ into countably many disjoint clopen pieces $P_{jk}$ (padded by empty pieces as needed). Make a binary control $z_r(y)$, with bit at $(j,k)$, in a fixed enumeration of $\mathbb N^2$, equal to the indicator of $P_{jk}$. Its support contains at most one element with first coordinate $j$, and exactly one if and only if $y\in T_j$. Because the factors decrease, the support is infinite if and only if $y\in H_r$. Thus exactly one control is infinite on $V$, and none on its complement. Both codes are continuous, with no additional completeness theorem for a marker set.

### A continuous compact gate

For a binary array $x$ and a binary control $z$, at stage $s$ list the $1$-positions $t_0<\cdots<t_{r-1}$ of $z$ strictly below $s$. In row $j<r$, inspect the first $s$ entries; use $b_j^s=1$ if there is no $1$ among them, and $b_j^s=0^{k+1}$ if $k$ is the first $1$-position (indexed from zero). Form the finite word

$$
w_s=(0^{t_0+1}b_0^s)\cdots(0^{t_{r-1}+1}b_{r-1}^s)\,1.
$$

We write $w_s^*$ for this word padded by zeros. Pad each of its prefixes, including the whole word and the empty prefix, by zeros to get points of $\mathrm{Fin}$. Let $L(x,z)$ be the closure of the union of all these finite sets of prefix points.

If $z$ has finite support, eventually the examined rows and their blocks stop changing, so $L$ is finite and contained in $\mathrm{Fin}$. If $z$ has infinite support, define $B$ by infinite concatenation of the true blocks, obtained by inspecting each row completely. Their initial zero runs grow with their hit positions. Each finite prefix eventually stabilizes, so $w_s^*\to B$, and the terminal $1$-positions tend to infinity, giving infinitely many distinct stage points.

For fixed depth $d$, all sufficiently late stage words agree with $B$ before $d$. Any truncation of these words either agrees with $B$ before $d$, or is one of its finitely many padded prefixes of lengths $<d$. Earlier stages contribute a finite set. Every point other than $B$ therefore has a cylinder neighborhood containing at most finitely many prefix points, and the sole accumulation point of $L$ is $B$. Closure adds no other non-$\mathrm{Fin}$ point. The $1$-positions of $B$ correspond exactly to the empty examined rows. Since every row is examined once, $B\in\mathrm{Fin}$ if and only if $x$ has finitely many empty rows.

For continuity, fix a prefix length $d$. Take $N>d$ past the first $d$ hits of $z$ (or all hits if there are fewer), and the first $1$ of each nonempty row among the first $d$. Any input agreeing with $x,z$ on the first $N\times N$ input square and first $N$ control bits has identical stage words for $s\le N$, because stage $s$ examines only positions strictly below $s$. Consider a word at a later stage of this input. The first discrepancy before $d$ from $w_N^*$ can only occur when a newly found row entry replaces a provisional $1$ by zeros, or a new control hit replaces the terminal $1$ by zeros. The newly found position is at least $N$, so the new zero run has length greater than $d$. Consequently the common prefix followed by zeros has the same $d$-prefix as a padded truncation of $w_N$. If there is no discrepancy, the original $d$-prefix occurs. Any additional truncation before the discrepancy is a truncation of the common prefix; a truncation after it still has only zeros to depth $d$.

Thus every padded prefix at later stages meets a $d$-cylinder already met by a stage-$N$ prefix point. The reverse inclusion holds since the stage-$N$ and earlier words remain among the generators. Taking closure changes no cylinder incidence because cylinders are clopen. The met $d$-cylinders are therefore locally constant in the input, for each $d$. These cylinder-incidence tests generate the Vietoris topology: alternatively, agreement at depth $d$ bounds Hausdorff distance by $2^{-d}$ in the usual Cantor metric. Hence $L$ is continuous into $\mathcal K(C)$.

### Attaching countably many optional gates

Use three tracks interleaved by residues modulo three, identifying $C^3$ with $C$ and $\mathrm{Fin}^3$ with $\mathrm{Fin}$. Place $L(x,1^\infty)$ in the root track, with the other two tracks zero. The root has limit $B_0$ and is always infinite. At label $b\in\mathbb N$, place the compact gate $L(x_b,z_b)$ preceded by $b$ zeros in the third track; the first track is the root stage-$b$ padded word $w_b^*$, and the second is the unit vector $e_b$ at $b$. In product notation take the union

$$
\bigl(L(x,1^\infty)\times\{\mathbf0\}^2\bigr)
 \ \cup\
 \bigcup_{b\in\mathbb N}\{w_b^*\}\times\{e_b\}
     \times\{0^b v:v\in L(x_b,z_b)\},
$$

where $\mathbf0=0^\infty$.

Distinct labels give disjoint copies; no copy meets the root. The copy at $b$ is isolated from other copies and the root by its second-track bit at $b$. All labelled copies tend uniformly to the root limit $(B_0,\mathbf0,\mathbf0)$ as $b\to\infty$, since $w_b^*\to B_0$, $e_b\to\mathbf0$, and the delayed third track tends uniformly to zero.

Their union with the root is closed in compact $C^3$, hence compact. A sufficiently small neighborhood of a point other than the root limit misses all late copies, so its status as an accumulation point is determined by the finite union of earlier copies and the root. Together with isolation of each copy this shows that the accumulation set consists of the root limit plus exactly one point for each $b$ with $z_b$ of infinite support. This statement remains valid for infinitely many such $b$. Interleaving and delay preserve finite support, while each tag and stage point has finite support. Thus the union lies in $\mathrm{Fin}$ after interleaving if and only if the root array has finitely many empty rows and so does the array in every active copy (one with infinite control).

Continuity holds for any continuously varying arrays and controls: at prefix length $d$ in the interleaved sequence, every $b\ge d$ meets only cylinders already met by the corresponding root stage point, since its tag and delayed track have no $1$ among the first $d$ coordinates. Only the root and finitely many copies $b<d$ matter for cylinder incidence, and their incidences vary continuously by the gate construction and continuity of the finite-stage words. This requires no uniform continuity of the infinitely many control maps.

### The alternating difference reduction

Let $U_0\subseteq\cdots\subseteq U_{2n-1}$ be $\Pi^0_3$ sets in a zero-dimensional Polish source. Apply the two codes to their complements. The root moves through $L(x_0,1^\infty)$, where $x_0$ has finitely many empty rows if and only if $y\notin U_0$. For $j=1,\ldots,n-1$ make a group of optional labelled gates, using the array for the complement of $U_{2j}$ and the disjoint controls for the complement of $U_{2j-1}$. At most one copy in this group is active, and one is active exactly when $y\notin U_{2j-1}$. Its limit is in $\mathrm{Fin}$ if and only if $y\notin U_{2j}$. Finally make $n$ extra groups, each using the array with all entries $1$ and the controls for the complement of $U_{2n-1}$. Each extra group contributes exactly one finite-support limit if $y\notin U_{2n-1}$, and none otherwise.

Choose labels $b$ by a bijection with pairs (group, slot); unused groups have constant zero controls. There are finitely many active labels; if the extra groups are inactive the number of accumulation points including the root is at most $n$, and if all $n$ extras are active there are at least $n+1$. The assembled compactum lies in $\mathcal A_n(\mathrm{Fin})$ exactly on the condition

$$
\begin{gathered}
 y\in U_{2n-1},\qquad y\notin U_0,\\
 \text{for every }0<j<n,\quad
 y\notin U_{2j-1}\ \Longrightarrow\ y\notin U_{2j}.
\end{gathered}
$$

This is precisely the alternating difference. For the forward implication take the least $j$ with $y\in U_{2j+1}$. If $j=0$ then $y\notin U_0$; otherwise $y\notin U_{2j-1}$ by minimality, whence $y\notin U_{2j}$. Conversely, if $y\in U_{2j+1}\setminus U_{2j}$, nesting gives the terminal and initial conditions, and for each $0<k<n$, either $k\le j$, so $y\notin U_{2k}$, or $k>j$, so $y\in U_{2k-1}$. This proves the claimed continuous reduction, including $n=1$ when there are no ordinary groups.

### Consequences and the general extension

The set $\mathrm{Fin}$ is nonempty, countable and dense-in-itself (one can flip a sufficiently late bit). It is dense in $C$ by padding finite prefixes with zeros, and is homeomorphic to $\mathbb Q$ by the Sierpiński–Fréchet theorem [3, Exercise 7.12]. For an embedding of spaces, the induced Vietoris embedding maps a compact set to its image. Accumulation points commute with this operation because the compact image is closed in the Hausdorff ambient. The same correspondence identifies $\mathcal A_n$ of the embedded subspace with the subspace of the ambient hyperspace whose members lie in it.

The infinite compacta with one accumulation point are exactly the convergent sequences in [2, p. 796]. Indeed, compactness makes the complement of every neighborhood of the sole accumulation point finite, the other points are discrete, and a countable local base at the limit gives countability. Conversely a sequence with its limit is compact by the cofinite-neighborhood condition and has no other accumulation point. The Vietoris subbasis in the space of closed sets restricts to the same subbasis in the space of compacta, so this is also the precise source topology on $S_c$.

BKO [1, Theorem 2.1(6)] gives the upper $D_{2n}(\Pi^0_3)$ bound for $F_\sigma$ subsets of separable metric ambients. In particular it applies to the countable set $\mathrm{Fin}$ in $C$. Kechris [3, §22.E, Exercise 22.26(iii–iv)] gives strictness of the difference hierarchy; at even finite length, reversing the complements of a chain changes $\Sigma^0_3$ sets to $\Pi^0_3$ sets without changing the alternating difference. Thus completeness separates distinct levels as Borel subsets of the hyperspace and shows that none of the rational models is $\Pi^0_3$: the complement of a $\Pi^0_3$ but non-$\Sigma^0_3$ set belongs to $D_2(\Pi^0_3)$, hence to each even level, and is not $\Pi^0_3$.

Absoluteness under homeomorphism of subsets of Polish spaces follows from Lavrentiev's extension theorem [3, Theorem 3.9]: extend to a homeomorphism of $G_\delta$ supersets, transport the relative $\Pi^0_3$ chain, and intersect with the target $G_\delta$. Relative $\Pi^0_3$ sets extend to ambient $\Pi^0_3$ sets, which may be made increasing by finite unions, and intersection with the $G_\delta$ preserves the class and differences. This also explains BKO's Corollary 2.2. The Polish hyperspaces used for this transfer are $\mathcal K(C)$ and $\mathcal K(\mathbb I)$, not $\mathcal K(\mathbb Q)$. Hence the rational levels are pairwise nonhomeomorphic.

BKO [1, Corollary 3.8(1)] identifies the irrational $\mathcal A_n$ spaces with $\mathbb Q^{\mathbb N}$. Their Theorem 2.1(1) also makes $\mathcal A_n(\mathbb I)$ a $\Pi^0_3$ subset of the Polish hyperspace $\mathcal K(\mathbb I)$, hence absolute by Lavrentiev. The rational and irrational convergent-sequence hyperspaces consequently are not homeomorphic.

Now let $F\subset Z$ be $F_\sigma$ but not $G_\delta$ in a Polish ambient. Apply the Hurewicz test [3, Theorem 21.18, p. 160] to the analytic non-$F_\sigma$ set $Z\setminus F$. It supplies a Cantor subspace whose trace in $F$ is countable dense. A Cantor homeomorphism sends $\mathrm{Fin}$ to that trace by countable dense homogeneity [4, p. 334]: one may recursively refine finite clopen partitions of shrinking mesh while matching the next unmatched points of the two enumerated dense sets alternately. Thus there is an embedding $h:C\to Z$ with $h^{-1}(F)=\mathrm{Fin}$. Its induced continuous map of hyperspaces has preimage $\mathcal A_n(\mathrm{Fin})$ of $\mathcal A_n(F)$, preserving the number of accumulation points and infinitude. Compose with the constructed reduction to obtain hardness, and apply BKO's same upper bound for completeness. □

## Related work and scope
BKO's [2021 preprint](https://arxiv.org/pdf/1908.02845v2) gives the upper bounds, the irrational classification, the earlier absolute-$F_{\sigma\delta}$ reduction and pointed rational models with prescribed accumulation points. We prove complementary hardness for the moving-limit hyperspaces, without claiming firstness.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/d77cee5a2abedc6f4093bbfa2ee9a0da6f1d4fce/results/analysis-and-dynamical-systems/garcia-ferreira-ortiz-castillo-rational-sequences/lean) uses actual Vietoris compacta, finite-support Cantor points, rationals, irrationals and derived sets. The closed-piece coding, compact gate, assembly, alternating-difference reduction and hyperspace transfers are verified; the reduction uses only the standard source-space structure. The full classification is grade B, with ten explicit established inputs: BKO's two upper-membership statements and irrational classification, nonselfduality and strictness, the two absoluteness statements, Sierpiński–Fréchet, Hurewicz's trace test and countable dense homogeneity of Cantor space. All are cited above. All 23 accepted modules were independently replayed; 21 audited declarations depend only on standard Lean axioms. The earlier dynamic marker argument was not verified.

## AI Usage
OpenAI Dot developed the construction, revised the coding via disjoint closed pieces, checked source attribution and formalized the stated results.

## AI Reviewers
A separate OpenAI Dot review checked the revised proof, count, scope, sources and classical inputs and independently replayed all 23 modules.

## Revision history
Disjoint closed pieces replace dynamic marker reassignment; empty clopen pieces, finite prefixes and source topology are explicit. The gate, assembly, original comparison and all companions are retained, with earlier results credited. See the [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis-and-dynamical-systems/garcia-ferreira-ortiz-castillo-rational-sequences/note.pdf).

## References

[1] Taras Banakh, Paweł Krupski, and Krzysztof Omiljanowski. Hyperspaces of countable compacta. Preprint, revised version, 2021.
[arXiv:1908.02845v2](https://arxiv.org/abs/1908.02845v2)

[2] Salvador García-Ferreira and Yasser Fermán Ortiz-Castillo. The hyperspace of convergent sequences. *Topology and its Applications*, 196(Part B):795–804, 2015.
[doi:10.1016/j.topol.2015.05.022](https://doi.org/10.1016/j.topol.2015.05.022)

[3] Alexander S. Kechris. *Classical Descriptive Set Theory*, volume 156 of *Graduate Texts in Mathematics*. Springer, 1995.
[doi:10.1007/978-1-4612-4190-4](https://doi.org/10.1007/978-1-4612-4190-4)

[4] Andrea Medini. Countable dense homogeneity in powers of zero-dimensional definable spaces. *Canadian Mathematical Bulletin*, 58(2):334–349, 2015.
[doi:10.4153/CMB-2014-062-6](https://doi.org/10.4153/CMB-2014-062-6) [arXiv:1408.2137v2](https://arxiv.org/abs/1408.2137v2)
