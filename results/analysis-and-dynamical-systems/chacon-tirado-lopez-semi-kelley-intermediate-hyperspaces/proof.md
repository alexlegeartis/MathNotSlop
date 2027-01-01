# No semi-Kelley intermediate hyperspace for the doubled spiral (2021)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First published 29 December 2026; revised 1 January 2027.  
Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/), Note 2264.

## Abstract

We prove that the answers to Questions 4.4 and 4.7 of Chacón-Tirado and López (2021) are negative: for the doubled-spiral Kelley continuum $X$ of Castañeda-Alvarado and Vidal-Escobar, no continuum between its subcontinuum hyperspace $C(X)$ and its full hyperspace $2^X$ is semi-Kelley. A continuous angular center traps connected families of arbitrary compact sets in one winding class, giving two incomparable maximal limit continua that persist in every intermediate hyperspace.

A continuum is a nondegenerate compact connected Hausdorff space. Write $2^X$ for its Vietoris hyperspace of nonempty closed subsets and $C(X)$ for the connected members, including singletons. A compact metric continuum $X$ has the property of Kelley if, whenever $p_j\to p$ in $X$ and $A\in C(X)$ contains $p$, there exist $A_j\in C(X)$ containing $p_j$ and converging to $A$ in the Hausdorff metric.

Chacón-Tirado and López [2, p. 256] asked the following two questions.

> Does every Kelley continuum $X$ admit a semi-Kelley continuum $H$ with $C(X)\subseteq H\subseteq 2^X$? Is $2^X$ semi-Kelley for the particular continuum $X$ of Castañeda-Alvarado and Vidal-Escobar [1, Example 2.1]? [Chacón-Tirado and López (2021), Questions 4.4 and 4.7, p. 256](https://www.fcfm.buap.mx/assets/docs/publicaciones/articulos/mat/ChaconTirado-et_al-2021.pdf#page=17) [2] (paraphrased).

Their Theorem 4.2 establishes the converse implication: a semi-Kelley intermediate continuum can exist only if $X$ is Kelley.

We recall their exact definition of semi-Kelley. Let $Y$ be a continuum. For $U\subset C(Y)$ open, put

$$
F(U)=\{D\in C(Y): D\subseteq E
                         \ \text{for some } E\in U\}.
$$

A subcontinuum $M\subseteq K$ of a subcontinuum $K$ of $Y$ is a *Hausdorff maximal limit continuum in $K$* if, for every $L\in C(Y)$ with $M\subsetneq L\subseteq K$, there is an open neighborhood $U$ of $L$ in $C(Y)$ for which $F(U)$ is not a neighborhood of $M$ in $C(Y)$. The continuum $Y$ is semi-Kelley if any two Hausdorff maximal limit continua in any one $K\in C(Y)$ are comparable by inclusion [2, pp. 245--246 and 250, Definitions 3.1 and 3.15].

**Theorem 1.**

Let $X$ be the continuum of Castañeda-Alvarado and Vidal-Escobar [1, Example 2.1]. Then $X$ is Kelley and every continuum $Y$ with

$$
C(X)\subseteq Y\subseteq 2^X
$$

fails the property of semi-Kelley.

In particular the result covers strict intermediate hyperspaces as well as both endpoints. It answers Questions 4.4 and 4.7 negatively.

## The doubled spiral and a continuum of small arcs

In polar coordinates $(r,\varphi)$ with angles understood modulo $2\pi$, the specified example [1, p. 361] consists of the following circles, four spirals, and joining arc. Put

$$
\begin{aligned}
 R&=\{r=1\}, & S&=\{r=3\},\\
 R_m&=\{r=1+(2\pi m)^{-1}\}, & S_m&=\{r=3-(2\pi m)^{-1}\}
\end{aligned}
\qquad(m\geq1).
$$

For an unwrapped parameter $t\geq2\pi$ define

$$
\begin{array}{ll}
 P_R(t)=(1+1/t,t), & I_R(t)=(1-1/t,t),\\
 P_S(t)=(3-1/t,t), & I_S(t)=(3+1/t,t).
\end{array}
$$

The joining arc $\Lambda$ is given by

$$
r=3-\frac{1}{2\pi}+\frac{1-2\pi}{2\pi^2}\varphi,
 \qquad 0\leq\varphi\leq2\pi.
$$

We write $X$ for the union of all these sets. Thus $\Lambda$ joins $q_1=(3-1/(2\pi),0)$ to $p_1=(1+1/(2\pi),0)$ and is contained in the closed annulus with those two radii. Its interior meets neither spiral-and-circle structure. The radial reflection $r\mapsto4-r$ interchanges those two structures. Theorem 2.2(1) of [1] proves that this $X$ is Kelley; we use that result.

Equip $X$ with Euclidean distance, $2^X$ with the induced Hausdorff distance $d_{\mathrm H}$, and $C(Y)$ with the Hausdorff distance $D_{\mathrm H}$ induced by $d_{\mathrm H}|_Y$. These metrics generate the corresponding Vietoris topologies. Write $\theta:X\to S^1$ for the continuous angle map, and give $S^1$ its angular distance in $[0,\pi]$. Fix

$$
\ell=\pi/6,\qquad \eta=\ell/10.
$$

For $a\in[0,2\pi-\ell]$, let $M_R(a)$ be the circular arc of $R$ with angular interval $[a,a+\ell]$. The family

$$
M_R=\{M_R(a):0\leq a\leq2\pi-\ell\}
$$

is a nondegenerate subcontinuum of $C(X)$. Define two similar families $A_m$ and $B_m$, with the same parameter interval:

$$
\begin{aligned}
 A_m(a)&=\{(1+1/(2\pi m),v):a\leq v\leq a+\ell\},\\
 B_m(a)&=\{P_R(t):2\pi m+a\leq t\leq2\pi m+a+\ell\}.
\end{aligned}
$$

Each is a compact connected family of subcontinua, and both converge uniformly in $a$ to $M_R(a)$. All members have the same angular projections as the corresponding members of $M_R$.

Let $p_m=(1+1/(2\pi m),0)$. There are two links between successive families:

$$
A_m(0)\cap B_m(0)=\{p_m\},\qquad
 B_m(2\pi-\ell)\cap A_{m+1}(2\pi-\ell)=\{p_{m+1}\}.
$$

For either linked pair $E,F$, connect the two points $E,F$ of $C(X)$ by the following path. First enlarge $E$ by adding increasing subarcs of $F$ from the common endpoint, until reaching $E\cup F$. Then shrink $E$ to the common endpoint, retaining all of $F$. Every intermediate continuum is contained in $E\cup F$ and contains one of the full arcs $E,F$. The path is Hausdorff continuous and its angular projection is constant: $[0,\ell]$ for the first link and $[2\pi-\ell,2\pi]$ for the second.

Let $K_R$ be the closure in $C(X)$ of the union of the families $A_m,B_m$ and all their links. The chain

$$
A_1\longrightarrow B_1\longrightarrow
                    A_2\longrightarrow B_2\longrightarrow\cdots
$$

makes the union connected. The closure adds exactly $M_R$: each finite portion is compact, and as $m\to\infty$ the families converge uniformly to the corresponding members of $M_R$ while the links converge uniformly to its endpoint members. For the latter assertion, every member of a link has the specified full angular interval and lies within the union of the two arcs, whose radial differences from $R$ tend uniformly to zero. Hence $K_R$ is a continuum and

$$
K_R\cap 2^R=M_R.
\tag{1}
$$

Every member of $K_R$ projects by $\theta$ onto some $[a,a+\ell]$, $0\leq a\leq2\pi-\ell$.

Repeat this construction with $S,S_m,P_S$ to get $K_S$ and $M_S$, where $K_S\cap 2^S=M_S$. Connect $A_1(0)$ to the joining arc $\Lambda$ by the same grow-and-shrink path as before, using their common endpoint $p_1$. Similarly connect the counterpart on $S_1$ to $\Lambda$ at $q_1$. Both paths contain the point $\Lambda$ of $C(X)$, so their union is a compact connected family $K_0$, every member of which is contained in the closed annulus between radii $1+1/(2\pi)$ and $3-1/(2\pi)$.

Set

$$
K=K_R\cup K_0\cup K_S .
\tag{2}
$$

By construction $K$ is a subcontinuum of $C(X)$, hence also of any $Y$ in Theorem 1. Its two subcontinua $M_R,M_S$ are disjoint, and

$$
K\cap2^R=M_R,\qquad K\cap2^S=M_S .
$$

Moreover, every member of $K_0\cup K_S$ has all its points at distance at least $1/(2\pi)$ from $R$. The analogous separation holds at $S$.

## An angular center for compact sets

**Lemma 1.**

Let $E\subset S^1$ be nonempty and compact, and suppose its angular Hausdorff distance from some full arc $[a,a+\ell]$, with $0\leq a\leq2\pi-\ell$, is less than $\eta$. Then the shortest closed circular arc containing $E$ is unique and has length at most $\ell+2\eta$. The midpoint of that arc has a unique representative

$$
c(E)\in [\ell/2-\eta,2\pi-\ell/2+\eta]\subset(0,2\pi).
$$

On the class of compact sets in this assertion, $c(E)$ is continuous in the Hausdorff metric.

*Proof.* Lift $E$ to the real coordinate interval $[a-\eta,a+\ell+\eta]$, of length less than $\pi$. Its extrema $u,v$ obey

$$
|u-a|\leq\eta,\qquad |v-a-\ell|\leq\eta.
$$

Indeed, all its points are within $\eta$ of the full arc and its points approach each endpoint within $\eta$. In particular $0<\ell-2\eta\leq v-u\leq\ell+2\eta<\pi$. Any circular arc containing $E$ must contain these two extrema. The unique shorter arc from $u$ to $v$ already contains all of $E$, so it is the unique shortest enclosing arc. Its midpoint lies within $\eta$ of $a+\ell/2$, which proves the asserted range of its representative.

Around any fixed $E$ in the class, choose an open coordinate arc of length less than $\pi$ containing the shortest enclosing arc in its interior. All sufficiently Hausdorff-close compact sets $E'$ lie in this coordinate arc. Their coordinate extrema vary continuously, as does their midpoint modulo $2\pi$. The specified midpoint representative stays away from $0$ and $2\pi$, hence also varies continuously as a real number. This applies even when the point sets themselves straddle the cut at angle zero. □

In particular, for every $e\in E$ its angular distance from $c(E)$ is at most $(\ell+2\eta)/2<\pi/2$. Notice that the lemma makes no assumption that $E$ is connected.

## A clopen winding class

We treat the inner spiral $I_R$; the argument for $I_S$ is the radial reflection of this one. For each sufficiently large positive integer $n$ take the compact spiral strip

$$
J_n=\{I_R(t):2\pi n-\pi\leq t\leq 2\pi(n+1)+\pi\}.
$$

Its open parameter interval is open in $X$, since the part of $X$ of radius less than $1$ belongs only to $I_R$, and $t=1/(1-r)$ is a continuous coordinate there. All points of $J_n$ lie within distance $(2\pi n-\pi)^{-1}$ of $R$.

Choose $0<\delta<1/(8\pi)$ so small that

$$
d_{\mathrm H}(A,B)<\delta \quad\Longrightarrow\quad
    d_{\mathrm H}^{S^1}(\theta[A],\theta[B])<\eta
$$

for nonempty compact sets $A,B\subset X$. Such a choice is possible by uniform continuity of $\theta$. Let

$$
V=\{B\in2^X:d_{\mathrm H}(B,A)<\delta
                         \text{ for some } A\in K\}.
$$

For all large $n$, if $B\subseteq J_n$ and $B\in V$, a member $A\in K$ with $d_{\mathrm H}(A,B)<\delta$ must belong to $K_R$. Indeed, all points of $B$ have distance less than $1/(8\pi)$ from $R$, whereas all points of every member of $K_0\cup K_S$ have distance at least $1/(2\pi)$ from $R$. The angular center $c(B):=c(\theta[B])$ from Lemma 1 is therefore well-defined and continuous on the subspace of such $B$.

Define

$$
W_n=\{B\in V: B\subseteq J_n,\ 
                  |t(b)-2\pi n-c(B)|<\pi\ \text{for every }b\in B\}.
\tag{3}
$$

Here $t(b)$ is the unwrapped coordinate of $b$ on $I_R$. Thus all elements $b$ of any member $B$ of $W_n$ have the same winding integer relative to the center of the angular support of $B$.

**Lemma 2.**

For every sufficiently large $n$, the set $W_n$ is both open and closed relative to $V$.

*Proof.* For $B\in W_n$, the signed difference in (3) is in $(-\pi,\pi)$, so its absolute value equals the angular distance from $\theta(b)$ to $c(B)$. Lemma 1 improves the inequality to

$$
|t(b)-2\pi n-c(B)|\leq (\ell+2\eta)/2<\pi/2 .
\tag{4}
$$

Since $0<c(B)<2\pi$, all points of $B$ lie in the open parameter interval of $J_n$.

If $B_j\in W_n$ converge to $B\in V$, compactness of $J_n$ gives $B\subseteq J_n$. Continuity of the center and of $t$ on $J_n$, together with (4), proves that the same improved inequality holds for every $b\in B$: approximate $b$ by points of $B_j$ and pass to the limit. In particular $B\in W_n$, giving relative closedness.

For openness, fix $B\in W_n$. Compactness of $B$ inside the open parameter interval of $J_n$ implies that every sufficiently Hausdorff-close $B'\in V$ is contained in that interval. The coordinate $t$ is uniformly continuous on $J_n$, and the center is continuous there on the indicated class of compact sets. The strict inequality in (3) therefore persists for every $b'\in B'$ by the uniform slack in (4). Thus $W_n$ is relatively open. □

Define another family of subcontinua, now on the opposite spiral:

$$
M_{R,n}=\bigl\{\{I_R(t):2\pi n+a\leq t\leq2\pi n+a+\ell\}
                           :0\leq a\leq2\pi-\ell\bigr\}.
$$

It is a compact connected family in $C(X)$ and converges to $M_R$ in $D_{\mathrm H}$, by uniform radial convergence. For all sufficiently large $n$, it lies in $V$ and in $W_n$, since the center of each indicated arc is $a+\ell/2$. Lemma 2 implies that

$$
\text{every connected subset }D\subseteq V
          \text{ meeting }M_{R,n}\text{ is contained in }W_n .
\tag{5}
$$

In particular every such continuum meeting $M_{R,n}$ is trapped on the bounded $n$th strip and all its individual members are contained in $J_n$. This is the step that allows disconnected members of $2^X$: we impose connectedness on the family $D$, not on its individual compact sets. The reflected families $M_{S,n}\to M_S$ have the same property with strips converging toward $S$.

## Maximality in every intermediate hyperspace

*Proof of Theorem 1.* Fix a continuum $Y$ with $C(X)\subseteq Y\subseteq2^X$. The families $M_R$, $M_{R,n}$, $M_S$, $M_{S,n}$ and $K$ are all subcontinua of $Y$.

Let $L\in C(Y)$ with $M_R\subsetneq L\subseteq K$. There is an element $B\in L\setminus M_R$. Since $K\cap2^R=M_R$, pick a point $b\in B\setminus R$ and put $d=\operatorname{dist}(b,R)>0$. Let $U$ be the open $D_{\mathrm H}$-ball about $L$ in $C(Y)$ of radius less than $\min(\delta/2,d/4)$. If $D\in U$, two facts follow: every member of $D$ is within $\delta$ of some member of $K$, so $D\subset V$; and some member $B'\in D$ satisfies $d_{\mathrm H}(B',B)<d/4$.

For all sufficiently large $n$, suppose that $D$ also contains $M_{R,n}$. Since $D$ is connected and $M_{R,n}\subseteq W_n$, (5) gives $D\subseteq W_n$. Every point of each of its members then has distance less than $d/4$ from $R$. This applies to the member $B'$ and gives $\operatorname{dist}(b,B')\geq 3d/4$, contradicting $d_{\mathrm H}(B',B)<d/4$.

Thus, for every sufficiently large $n$, no $D\in U$ contains $M_{R,n}$. Because $M_{R,n}\to M_R$ in $C(Y)$, the set $F(U)$ is not a neighborhood of $M_R$. This proves that $M_R$ is a Hausdorff maximal limit continuum in $K$, according to the definition above. The reflected argument shows that $M_S$ is another one. They are nonempty and disjoint, so they are not comparable by inclusion. Hence $Y$ is not semi-Kelley. □

## Related work and scope

The circle-and-spiral geometry originates in the work of J. J. and W. J. Charatonik [4], electronically published in 2007, which concerns failure of the ordinary Kelley property for products and hyperspaces. Castañeda-Alvarado and Vidal-Escobar explicitly use this precursor in their 2017 Example 2.1. Their Theorem 2.2 proves the Kelley property of the specified $X$ and the failure of semi-Kelley for $C(X)$, for $X\times[0,1]$, and for small Whitney levels. The chain of arc families simplifies their Whitney-level construction by using fixed angular lengths.

An earlier example of the Charatoniks [3, Example 4.3, pp. 81--82] already gives a different Kelley continuum whose $2^X$ is not semi-Kelley. In that construction the witnesses in the full hyperspace are disconnected pairs from oppositely winding spirals, and they need not belong to an arbitrary intermediate hyperspace containing $C(X)$. The existence of some Kelley continuum with non-semi-Kelley full hyperspace is therefore not new. Illanes [5, Theorem 2.1] gives a general equivalent criterion for failure of semi-Kelley using components of the closure of a neighborhood. The proof here uses the definition in [2] directly.

The contribution is the clopen winding class of arbitrary compact sets, with witness families entirely in $C(X)$, for the *specified* 2017 example. This gives one counterexample simultaneously for every intermediate continuum and answers both questions on p. 256 of [2]. The more general implication questions 4.5 and 4.6 in that paper are not settled by this example. Lucas Wiman and Claude, in the [Topology by Example formalization](https://github.com/DRMacIver/topology-by-example/blob/2d12be5b6ff849c62dff873fc34ffec5d8d9a1bd/lean/TopologyByExample/OpenProblems/Solutions/KelleySpiral/Product.lean) (9 December 2026), treat the doubled spiral with a straight joining arc and a clopen strip obstruction for its product with an interval. Their result addresses the earlier product question rather than these hyperspace questions. They also [formalize the Kelley property of their model](https://github.com/DRMacIver/topology-by-example/blob/2d12be5b6ff849c62dff873fc34ffec5d8d9a1bd/lean/TopologyByExample/OpenProblems/Solutions/KelleySpiral/Kelley.lean#L74). We inspected these sources but did not replay them. The difference here is the angular center on arbitrary compact subsets, not the original spiral geometry.

## Verification

The independently replayed [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/4f442e78e592cddc861e846127f94a5d5877fbfd/results/analysis-and-dynamical-systems/chacon-tirado-lopez-semi-kelley-intermediate-hyperspaces/lean) verifies the exact Euclidean realization, the Vietoris hyperspaces and inclusion transport, all connected arc families and the clopen winding trap (using turns rather than radians), and the negative conclusion for every intermediate hyperspace. The sole established input is the Kelley property of the specified example, [1, Theorem 2.2(1), p. 363], expressed as the sequential Kelley property and related to the open-neighborhood definition in the formalization. Question 4.7 and the failure of semi-Kelley for every intermediate hyperspace are checked without that input. All seventeen modules were independently replayed.

## AI Usage

OpenAI Dot derived the fixed-angle chain and clopen winding-class argument, checked the historical questions, and investigated the related literature.

## AI Reviewers

Two independent OpenAI Dot agents checked the complete proof, the precise primary-source definitions and geometry, and relevant prior work; the second review was conducted without access to the first review's verdict. An independent formalization reviewer also replayed all seventeen exact Lean modules and checked the sole explicit classical theorem input.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/b8686af6b61832360890a8defcd80aa909639fab/results/analysis-and-dynamical-systems/chacon-tirado-lopez-semi-kelley-intermediate-hyperspaces/note.pdf) used order arcs to construct the middle bridge. We now use the same explicit grow-and-shrink links as in the other parts of the construction and record the precise formal verification and prior scope. The conclusions are unchanged.

## References

[1] Enrique Castañeda-Alvarado and Ivon Vidal-Escobar. Property of being semi-Kelley for the cartesian products and hyperspaces. *Commentationes Mathematicae Universitatis Carolinae*, 58(3):359–369, 2017.  
[doi:10.14712/1213-7243.2015.217](https://doi.org/10.14712/1213-7243.2015.217)

[2] Mauricio Chacón-Tirado and María de J. López. The property of semi-Kelley for Hausdorff continua. *Topology Proceedings*, 58:241–263, 2021.  
[doi:10.25071/a3aeb521](https://doi.org/10.25071/a3aeb521)

[3] Janusz J. Charatonik and Włodzimierz J. Charatonik. [A weaker form of the property of Kelley](https://topology.nipissingu.ca/tp/reprints/v23/tp23106.pdf). *Topology Proceedings*, 23:69–99, 1998.

[4] Janusz J. Charatonik and Włodzimierz J. Charatonik. Property of Kelley for the cartesian products and hyperspaces. *Proceedings of the American Mathematical Society*, 136(1):341–346, 2008.  
[doi:10.1090/S0002-9939-07-08650-9](https://doi.org/10.1090/S0002-9939-07-08650-9)

[5] Alejandro Illanes. Semi-Kelley continua. *Colloquium Mathematicum*, 163(1):53–69, 2021.  
[doi:10.4064/cm8053-11-2019](https://doi.org/10.4064/cm8053-11-2019)
