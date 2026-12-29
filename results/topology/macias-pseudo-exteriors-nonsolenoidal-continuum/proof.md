# Open-arc pseudo exteriors in a nonsolenoidal continuum (1998)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

Every proper subcontinuum of the suspension of an aperiodic minimal Cantor homeomorphism has a pseudo exterior homeomorphic to the open interval. Such a suspension need not be a solenoid, even when it comes from an irrational-rotation coding. The calculation gives a counterexample to Macías’s 1998 characterization question and identifies the two families of arcs that form each pseudo exterior.

## Original question

A continuum here is a nonempty compact connected metric space. Let $C(X)$ be its space of nonempty subcontinua, with the Hausdorff metric $H$, and let $C(X)^*=C(X)\setminus\{X\}$. In [Macías (1998), p. 266](http://topology.nipissingu.ca/tp/reprints/v23/tp23118.pdf#page=5), the pseudo exterior of $A\in C(X)^*$ is the space
$$
\xi_X(A)=\{B\in C(X):B\cap A\ne\varnothing,\ 
 \forall\varepsilon>0\ \exists C\in C(B):C\cap A=\varnothing,\quad H(B,C)<\varepsilon\}.
$$
In particular, $B=X$ is allowed. Macías defines an arc segment to be a space homeomorphic to $(0,1)$ (p. 265). After his calculation for solenoids, he asks:

> If $X$ is a continuum such that for every $A\in C(X)^*$, $\xi_X(A)$ is an arc segment, then must $X$ be a solenoid?

[Macías, *Pseudo exteriors in hyperspaces* (1998), p. 271](http://topology.nipissingu.ca/tp/reprints/v23/tp23118.pdf#page=10).

## Result

**Theorem.** Let $K$ be an infinite compact zero-dimensional metric space and $h:K\to K$ an aperiodic minimal homeomorphism. Its suspension
$$
M=(K\times[0,1])/((z,1)\sim(h(z),0))
$$
is a continuum, and $\xi_M(A)\cong(0,1)$ for every $A\in C(M)^*$. If $h$ has an irrational circle rotation as a factor, then $M$ is not circularly chainable and hence is not a solenoid. Such systems exist.

### Proper subcontinua are orbit segments

Use coordinates $[z,t]$ for $z\in K$, $t\in\mathbb R$, with $[z,t+1]=[h(z),t]$. The suspension is compact metrizable and admits the continuous flow $\phi_s[z,t]=[z,t+s]$. Aperiodicity gives injective orbit maps $\psi:\mathbb R\to M$, $\psi(s)=\phi_s(p)$. Every forward and backward half-orbit is dense: every nonempty open flow box contains a slice over a nonempty open subset of $K$, and the positive and negative iterates of each $h$-orbit meet that subset. In particular $M$ is connected, being the closure of a connected orbit. The restriction of $\psi$ to a compact interval is a homeomorphism onto its image, which is proper since a finite orbit segment meets the transverse copy of $K$ only finitely many times.

Conversely, any proper subcontinuum $D$ misses a nonempty open flow box and, after translating the time origin, misses a clopen-base transverse section $E=\{[u,0]:u\in U\}$ for some nonempty clopen $U\subset K$. We recall the standard first-return argument, also used in [Boroński, Clark and Oprocha, Proposition 3.3](https://doi.org/10.1007/s10884-021-10069-3). For $u\in U$, let $r(u)$ be the least positive integer with $h^{r(u)}u\in U$. Minimality and compactness imply a common finite upper bound for $r(u)$: the open sets $h^{-j}(U)$, $j\ge0$, cover $K$, and a finite subcover can be used after the first step. Each set $U_r=\{u\in U:r(u)=r\}$ is clopen because the return condition involves finitely many clopen tests.

Every point of $M\setminus E$ has a unique last visit to $E$ in its past and a unique upcoming next visit, since the orbit meets $U$ infinitely often in both directions. Thus the complement is parametrized by the finite disjoint union
$$
\bigsqcup_r U_r\times(0,r)\longrightarrow M\setminus E,\qquad
(u,s)\longmapsto\phi_s[u,0].
$$
This continuous bijection is a local homeomorphism: at noninteger times use the product flow box over $h^{\lfloor s\rfloor}(U_r)$, which is clopen; near an interior integer time the flow box crosses the identified ends using $h$. Consequently it is a homeomorphism. Connectedness forces $D$ into one $U_r\times(0,r)$ and then into a single fiber, since $U_r$ is totally disconnected. Its compact connected time set is a closed interval, possibly a singleton. This proves that every proper subcontinuum of $M$ is exactly a finite orbit segment.

### Compute the pseudo exterior

Fix a proper subcontinuum $A=\psi([a,b])$, where $a\le b$, and $\psi$ is the orbit parametrization. If $B$ is proper and meets $A$, it belongs to the same orbit and therefore is $\psi([c,d])$. Both sets lie on the image of one compact interval. On this interval, $\psi$ and its inverse are uniformly continuous, so Hausdorff convergence is equivalent to Hausdorff convergence of compact subsets of the real interval.

Any subcontinuum of $B$ disjoint from $A$ corresponds to a closed interval inside $[c,d]\setminus[a,b]$. For such intervals to converge to $[c,d]$, every strict interior point of $[c,d]$ must eventually belong to them (both endpoints converge). Thus $[a,b]$ cannot contain any interior point of $[c,d]$. Also $c=d$ is impossible, since $B$ meets $A$ and then has no nonempty subcontinuum disjoint from $A$. As the two intervals meet, their intersection is precisely one endpoint of $[c,d]$; the remainder is outside $[a,b]$. Conversely, if they touch in just that fashion, delete a sufficiently short interval at the common endpoint. It follows that the proper members of $\xi_M(A)$ are exactly
$$
L(s)=\psi([a-s,a]),\qquad R(s)=\psi([b,b+s]),\qquad s>0.
$$
The two families are disjoint, even if $a=b$.

The full continuum $M$ also belongs to $\xi_M(A)$. Indeed, the intervals $\psi([b+1,b+1+s])$ avoid $A$, and as $s\to\infty$ they converge to $M$ in Hausdorff distance because their increasing union is dense in compact $M$. Hence
$$
\xi_M(A)=\{L(s):s>0\}\cup\{M\}\cup\{R(s):s>0\}. \tag{1}
$$

The functions $L$ and $R$ are continuous in the Hausdorff topology, and both approach $M$ as $s\to\infty$. As $s\downarrow0$, they approach the excluded singletons $\{\psi(a)\}$ and $\{\psi(b)\}$, respectively. Define $F:[-1,1]\to C(M)$ by
$$
F(t)=
\begin{cases}
 L(1/|t|-1),&-1\le t<0,\\
 M,&t=0,\\
 R(1/t-1),&0<t\le1,
\end{cases}
$$
where $L(0),R(0)$ denote those endpoint singletons. The stated limits give continuity, and (1) makes $F|_{(-1,1)}$ a continuous bijection onto $\xi_M(A)$. Its inverse is continuous: if $F(t_j)$ converges to a member of $\xi_M(A)$, each subsequential limit of $t_j$ in $[-1,1]$ is interior, since endpoint images are excluded, and maps to the given member. Injectivity there forces all subsequential limits to coincide. This also covers singleton $A$, when the two excluded endpoints have the same image. We obtain $\xi_M(A)\cong(-1,1)\cong(0,1)$.

### A nonsolenoidal suspension

For completeness, we describe the classical irrational-rotation coding underlying a suitable base system. Fix irrational $\alpha\in(0,1)$, put $\mathbb T=\mathbb R/\mathbb Z$, and write $R_\alpha x=x+\alpha$. Define $b(x)=0$ on $[0,1-\alpha)$ and $b(x)=1$ on $[1-\alpha,1)$. Let
$$
K=\overline{\{(x,(b(R_\alpha^j x))_{j\in\mathbb Z}):x\in\mathbb T\}}
 \ \subset\ \mathbb T\times\{0,1\}^{\mathbb Z}.
$$
The map $h(x,u)=(R_\alpha x,\sigma u)$, with $(\sigma u)_j=u_{j+1}$, is a homeomorphism of $K$. Its first-coordinate projection $\pi$ onto $\mathbb T$ intertwines $h$ with $R_\alpha$.

The second-coordinate projection on $K$ is injective. For two distinct angles, the partition arc and its translate by their nonzero difference disagree on an open subinterval away from boundaries. Some rotation iterate of the first angle enters that interval, so the two angles have different symbols at that position, including in the graph closure. Compactness makes $K$ homeomorphic to a closed subspace of the binary sequence space and thus zero-dimensional.

To see minimality, take a nonempty relatively open subset of $K$. It contains a graph point in a basic neighborhood specifying an angle interval and finitely many symbols. The finite code is right-locally constant in circular order; inside that neighborhood choose a nonempty open angle interval $J$ that avoids the finitely many relevant partition boundaries and realizes the specified symbols. Every graph-closure point over $J$ lies in the neighborhood. Irrational rotation is minimal in both directions, so every forward and backward $h$-orbit meets that neighborhood. Thus $h$ is minimal. It has no periodic point because of the rotation factor; $K$ is infinite and has no isolated point by minimality and compactness. This is a Cantor system.

On the suspension, define
$$
P([z,t])=e^{2\pi it},\qquad Q([z,t])=e^{2\pi i(\pi(z)+\alpha t)}.
$$
Both functions are well defined across the gluing $[z,t+1]=[h(z),t]$. If $m,n$ are integers not both zero, the map $P^mQ^n:M\to S^1$ is not null-homotopic. Otherwise it admits a continuous real lift $g$ under the exponential covering, by lifting a homotopy from a constant map. The flow gives
$$
g(\phi_s(p))-g(p)=(m+n\alpha)s
$$
for every $s\in\mathbb R$: the two sides agree modulo $\mathbb Z$, and their continuous difference is zero at $s=0$. Since $m+n\alpha\ne0$, this contradicts boundedness of $g$ on compact $M$.

In contrast, on any circularly chainable continuum $Y$, two circle-valued maps have some nontrivial integer product that is null-homotopic. To verify this, choose a circular-chain open cover of small enough mesh that both maps have oscillation less than $1/4$ in chord distance on every member. The mesh can be chosen less than $\operatorname{diam}(Y)/4$ for nondegenerate $Y$, ensuring at least four members. Its nerve $N$ is a connected subgraph of a polygon, hence a path or a cycle. A partition of unity subordinate to the cover gives a map $f:Y\to|N|$. For each of the two maps, assign to each nerve vertex the value at a point in the corresponding open set, and interpolate on edges by normalized linear interpolation in $\mathbb C$. The endpoint values differ by less than $1/2$ because an edge means the two open sets intersect. The interpolations are therefore well defined. At each $y\in Y$ the active vertex values are within $1/4$ of the original map value, so the resulting pullback is homotopic to the original map by normalized interpolation.

The homotopy classes of circle-valued maps on a path form the trivial group, and on a cycle form $\mathbb Z$ by winding number. There is consequently a nontrivial integer relation between the two nerve maps up to homotopy, and also between their pullbacks to $Y$. The maps $P,Q$ on the suspension violate this property. Thus $M$ is not circularly chainable. Macías's definition of a solenoid requires circular chainability, so this $M$ is a nonsolenoidal continuum satisfying (1) for every proper subcontinuum. This answers the question.

## Related Work

The underlying spaces are classical. [Gutek and van Mill (1982), p. 67](https://staff.fnwi.uva.nl/j.vanmill/papers/papers1982/tp07106.pdf#page=6) explicitly credit R. D. Anderson for a nonsolenoidal minimal Cantor suspension, describe the split-circle irrational-rotation construction and note its proper arcs. Their Theorem 2 (p. 65) establishes indecomposability for suspensions with dense orbits. [Hagopian (1977), Theorem 2, p. 434](https://msp.org/pjm/1977/68-2/pjm-v68-n2-p11-p.pdf#page=11) established the characterization of solenoids using homogeneity and proper nondegenerate subcontinua being arcs. The new assertion here concerns pseudo exteriors, not the construction of the continuum or the characterization by homogeneity.

The first-return geometry is a well-known ingredient; [Boroński, Clark and Oprocha (2023), Proposition 3.3 and Corollary 3.5](https://doi.org/10.1007/s10884-021-10069-3) give this argument and identify the path components with the composants. The authors' paper was published online in 2021. [Clark (2000), §4](https://www.math.uh.edu/~hjm/pdf26%284%29/04clark.pdf#page=6) studies generalized Denjoy continua. The [Clark–Sullivan (2004)](https://doi.org/10.1016/j.topol.2003.11.005) result relates suspensions of minimal subshifts of minimal block growth to Denjoy continua; we do not claim a new rotation coding or cohomological obstruction for them.

Macías's own Theorem 2 (p. 267) establishes that $X$ belongs to every pseudo exterior of a proper subcontinuum if and only if $X$ is indecomposable. His Remarks 10 and 11 (pp. 269–271) give related order-arc calculations for the generalized Warsaw circle and circle; the latter has two order rays. His Remark 7 (p. 268) shows disconnected pseudo exteriors can occur in the Knaster continuum, so indecomposability alone is insufficient. Formula (1) adapts the two-ray argument to an entire class of minimal Cantor suspensions and supplies a counterexample to the proposed solenoid characterization. Later work on [uniqueness of hyperspaces of indecomposable arc continua (Hernández-Gutiérrez, Illanes and Martínez-de-la-Vega, 2014)](https://doi.org/10.3336/gm.49.2.14), including Theorem 3.1, concerns hyperspace uniqueness rather than pseudo exteriors. Searches of the question and equivalent descriptions in subsequent literature, including recent work since 2025, did not identify this particular calculation; that search is not a claim of exhaustive priority.

## AI Usage

OpenAI Dot developed the pseudo-exterior calculation, checked the original source and relevant literature, and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot reviewer independently checked the original question, the proof for all proper subcontinua including singletons, the circular-chain obstruction, and the scope of the prior work. The reviewer identified earlier construction credit to Anderson via Gutek and van Mill and verified the source's earlier order-arc calculation. No mathematical defect was found in the reviewed proof. This was an AI review, not human peer review or formal verification.

## References

1. Sergio Macías, [*Pseudo exteriors in hyperspaces*](http://topology.nipissingu.ca/tp/reprints/v23/tp23118.pdf), Topology Proceedings **23** (1998), 263–274.
2. Andrzej Gutek and Jan van Mill, [*Continua that are locally a bundle of arcs*](https://staff.fnwi.uva.nl/j.vanmill/papers/papers1982/tp07106.pdf), Topology Proceedings **7** (1982), 63–69.
3. Charles Lemuel Hagopian, [*A characterization of solenoids*](https://msp.org/pjm/1977/68-2/pjm-v68-n2-p11-p.pdf), Pacific Journal of Mathematics **68** (1977), 425–435.
4. Jan P. Boroński, Alex Clark and Piotr Oprocha, *New Exotic Minimal Sets from Pseudo-Suspensions of Cantor Systems*, Journal of Dynamics and Differential Equations **35** (2023), 1175–1201. [DOI:10.1007/s10884-021-10069-3](https://doi.org/10.1007/s10884-021-10069-3).
5. Alex Clark, [*Solenoidalization and denjoids*](https://www.math.uh.edu/~hjm/pdf26%284%29/04clark.pdf), Houston Journal of Mathematics **26** (2000), 661–692.
6. Alex Clark and Michael C. Sullivan, *The Linking Homomorphism of One-Dimensional Minimal Sets*, Topology and its Applications **141** (2004), 125–145. [DOI:10.1016/j.topol.2003.11.005](https://doi.org/10.1016/j.topol.2003.11.005).
7. Rodrigo Hernández-Gutiérrez, Alejandro Illanes and Verónica Martínez-de-la-Vega, *Uniqueness of hyperspaces of indecomposable arc continua*, Glasnik Matematički **49** (2014), 421–432. [DOI:10.3336/gm.49.2.14](https://doi.org/10.3336/gm.49.2.14).
