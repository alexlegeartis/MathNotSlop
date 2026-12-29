# Intermediate Feature Ratios for Folding and Punching Paper (2017)

## Question and theorem

Asao, Demaine, Demaine, Hosaka, Kawamura, Tachi, and Takahashi, [*Folding and Punching Paper*](https://doi.org/10.2197/ipsjjip.25.590), J. Inf. Process. 25 (2017), 590–600, define radial and projected feature ratios in Definitions 3.5 and 3.6 at p. 593. Having proved an upper inflation factor \(O(n^2)\) and given lower examples of order \(\Omega(n)\), they ask in [§8, p. 599](https://www.jstage.jst.go.jp/article/ipsjjip/25/0/25_590/_pdf#page=10): “Is the tight bound one of these extremes, or something in between?”

Let \(P=\{p_1,\ldots,p_n\}\subset\mathbb R^2\) be distinct points, \(n\ge2\). Write \(D,\ell\) for largest and smallest positive pair distances, with \(r=D/\ell\). For bounded paper the four bounding rectangle corners are included in computing \(D,\ell\). With exterior origin \(o\) and orthonormal directions \(u,u^\perp\), define
\[
r'(o)=\frac{\max_i|p_i-o|}{\min_{i<j}\big||p_i-o|-|p_j-o|\big|},\qquad
r''(u)=\frac{\max_{i,j}|u^\perp\cdot(p_i-p_j)|}{\min_{i<j}\min(|u\cdot(p_i-p_j)|,|u^\perp\cdot(p_i-p_j)|)}.
\]
Zero denominators are assigned \(+\infty\).

The worst-case quantities are \(W_{\rm rad}(n)=\sup_{P,\text{ paper}}\inf_{o\text{ exterior}}r'(o)/r\), and \(W_{\rm proj}(n)=\sup_P\inf_u r''(u)/r\).

**Theorem.** There exist absolute constants \(c,C>0\) such that, for all sufficiently large \(n\),
\[
\frac{cn^{3/2}}{\log n}\le W_{\rm rad}(n),\ W_{\rm proj}(n)\le Cn^{3/2}.
\]
Thus both worst-case quantities are \(\omega(n)\) and \(o(n^2)\), and \(\lim_{n\to\infty}\log W(n)/\log n=3/2\). This answers the explicit alternatives question for both ratios; the exact logarithmic correction is not determined.

## 1. Weighted pair sum and upper estimates
For points mutually separated by at least ℓ, the jth closest other point to any fixed point has distance d_j≥c_0 ℓ sqrt(j). Indeed, disjoint open disks of radius ℓ/2 centered at the j other points plus the fixed point fit in the disk of radius d_j+ℓ/2, so (j+1)(ℓ/2)^2≤(d_j+ℓ/2)^2. Rearrangement gives d_j≥(ℓ/2)(sqrt(j+1)−1), which is at least c_0 ℓ sqrt(j) for all j≥1. Summing j^{-1/2}≤2sqrt(n) yields
S=Σ_{i<j} ℓ/|p_i−p_j|≤ C_0 n^{3/2}.
This remains valid if ℓ is the smaller minimum separation after adjoining bounding-box corners. Put ε=a ℓ n^{-3/2}, with an absolute constant a>0 sufficiently small.

Projected case: fix pair difference v. On the direction circle, angles with |u·v|<ε have total arc length at most C_1 ε/|v|, since ε/|v|≤1/2 and neighborhoods of the two perpendicular directions have this total length; the same holds with u⊥. By the weighted bound, the union of all forbidden bands has length at most 2C_1 a C_0<2π if a is small enough. A remaining direction makes both projections of every pair at least ε. The numerator is at most D, so r′′≤D/ε=a^{-1} r n^{3/2}.

Radial case: include corners when defining D,ℓ. Put o=p_1+10D u, u unit; o is exterior to bounded paper because the bounding rectangle is within the ball B(p_1,D) by convexity. For i≠j write v=p_i−p_j and M=(p_i+p_j)/2−p_1, so |M|≤D. With R_i=|o−p_i|, 9D≤R_i≤11D. Exact identity:
|R_i−R_j| = 2|v·(10D u−M)|/(R_i+R_j).
If this is <ε, then |u·(v/|v|)−(v/|v|)·M/(10D)|<(11/10)ε/|v|. The middle level is in [−1/10,1/10]. For sufficiently small fixed a, entire band lies in [−1/2,1/2], where the cosine map on each monotone branch has derivative magnitude ≥sqrt(3)/2. Hence forbidden angles have total arc length at most C_2 ε/|v|. Their union again has total length less than 2π by shrinking a if necessary. Pick remaining u, so every radial gap ≥ε and r′≤11D/ε≤(11/a) r n^{3/2}. This proves both universal upper bounds.

## 2. A collision lemma for independently jittered scalar observations
Fix absolute constants b,c_1,C_3>0. Suppose N≥m²−1 independent real random variables Y_i have respective centers a_i in an interval of length at most C_3 m, and each law dominates c_1 times Lebesgue measure on [a_i−b,a_i+b]. There are constants c_2,c_3,C_4>0 (depending only on those fixed constants), such that for any 0<ε<b and all sufficiently large m,
P(min_{i≠j}|Y_i−Y_j|>ε) ≤ C_4 m exp(−c_2 m)+exp(−c_3 ε m³).
Proof: partition the interval of centers into at most B≤C_5 m bins of length b (last can be shorter). For all centers in any bin [s,s+b], their intervals [a_i−b,a_i+b] contain [s,s+b]. Thus each Y_i law in that bin can be written as p times the uniform distribution on J=[s,s+b] plus residual law of weight 1−p, where p=min(c_1 b/2,1/2)>0. Realize these mixtures with mutually independent Bernoulli(p) flags across all indices and independent uniform/residual draws. Let k be the occupancy of a bin. Use only large bins, k≥N/(2B); the others contain at most N/2 indices, so total large occupancy≥N/2, and each large bin has k≥c_4 m. Chernoff's inequality for Binomial(k,p), in the elementary form P(number of flags <pk/2)≤exp(−pk/8), and union bound show probability any large bin has fewer than pk/2 uniform draws is ≤ C_5 m exp(−c_5 m). Condition on all flags with these lower bounds. The flagged values remain independent uniforms in their respective bins. If s' uniform draws in an interval of length b have all pairwise distances >ε, ordering them and shifting the jth ordered value by (j−1)ε shows probability exactly (max{1−(s'−1)ε/b,0})^{s'}≤exp(−s'(s'−1)ε/b). For each large bin and all sufficiently large m, s'≥pk/2 gives s'(s'−1)≥c_6 k². Multiply conditional probabilities over large bins; absence of *any* close pair implies absence in every such flagged subcollection. Cauchy–Schwarz gives Σ_large k²≥(N/2)^2/B≥c_7 m³. Integrating flags proves the displayed bound. No assumption of identical distributions or equal bin occupancies.

## 3. Random separated point sets and uniform density domination
Let grid centers z_{ij}=(4i,4j), 0≤i,j≤m−1. Independently choose p_{ij} uniformly in the disk centered at z_{ij} of radius 1/4. There are N=m² points, separated by at least 7/2 and within B(0,C_6 m) for an absolute C_6. Diameter D≍m and width in every direction ≳m: opposite extreme grid corners in any unit direction have projection difference 4(m−1)(|u_x|+|u_y|)≥4(m−1); jitter changes it by at most 1/2. Thus for all realizations the usual point-only ratio r≍m. For radial case choose paper Q=[−2,4m+2]², so including its corners in computing D,ℓ still gives D≍m and ℓ≥c_8>0, hence r≍m. For exact arbitrary n rather than squares, take m=floor(sqrt(n)); after constructing the successful m² points, add n−m²≤2m additional deterministic separated points at unused grid centers in the next two rows (all separated from old points, contained in O(m) square). For radial paper enlarge the square modestly with corners at distance ≥1 from all points; its feature ratio still ≍m. Addition can only decrease each minimum gap, increase each relevant numerator, and the feature ratio r is still O(m). It suffices to prove the m² result.

For any fixed unit u, Y_{ij}=u·p_{ij} are independent, with centers a_{ij}=u·z_{ij} in interval length O(m). Jitter uniform on disk, so using coordinates (t,s) parallel/perpendicular to u, the rectangle |t|≤1/8, |s|≤1/16 lies inside the disk and gives density domination by a fixed positive multiple of Lebesgue on [a−b,a+b] with b=1/16.

For any fixed o∈R² (not just exterior), omit centers with |z−o|<1; there is at most one by separation. The other N≥m²−1 variables Y_{ij}=|p_{ij}−o| have centers a=R=|z_{ij}−o|≥1 lying in an interval of length O(m) by triangle inequality. Rotate jitter coordinates so t points radially outward. For |s|≤1/16 and |t|≤1/8, output g_s(t)=sqrt((R+t)^2+s²) is strictly increasing with derivative in (0,1]. Its values at t=−1/8,+1/8 bracket [R−1/16,R+1/16]: at lower end, g_s≤R−1/8+(1/16)^2/[2(R−1/8)]<R−1/16; upper end ≥R+1/8. Hence for any measurable E⊂[R−b,R+b], its preimage in the t interval has length at least length(E), e.g. because g_s is 1-Lipschitz. Integrating over s∈[−1/16,1/16] and dividing by disk area proves uniform Lebesgue domination as in the collision lemma, with absolute c_1. Dropping one variable can only raise the minimum gap, so the resulting bound also holds when all N variables used.

Consequently, uniformly in any fixed u or o, the probability of no pair gap ≤ε is at most C_4 m exp(−c_2 m)+exp(−c_3 ε m³).

## 4. Simultaneous all-axis and all-origin lower examples
Put ε=A log(m)/m³ for a sufficiently large absolute A. For m sufficiently large this is <b. Take a net of the unit circle with Euclidean mesh ε/(4C_6 m), consisting of O(m/ε)=O(m⁴) points. Take a Euclidean ε/4-net of the disk |o|≤R_0, R_0=4C_6²m²/ε (using square mesh and a slightly larger disk is harmless), of cardinality O((1+R_0/ε)^2)=O(m^{16}). The collision bound applies independently to each individual test input; independence across tests NOT required. By union bound, probability any net test lacks a pair gap ≤ε is at most O(m^{16}) [C_4 m exp(−c_2 m)+m^{-c_3 A}], <1 when c_3 A>18 and m large. Choose a realization passing every test.

For any direction u choose net u_0. A pair with small projection at u_0 has gap ≤ε+|u−u_0||p_i−p_j|≤ε+ε/2≤2ε at u; so every direction has a gap ≤2ε. For any origin |o|≤R_0 choose a net origin o_0. The pair distance-gap changes by at most 2|o−o_0|≤ε/2, hence there is a gap ≤2ε at o. For remote origins |o|=R>R_0, write o=Ru. Since |p|≤C_6 m and R>2C_6 m for large m, exact rationalization yields
0≤|Ru−p|−(R−u·p) = [|p|²−(u·p)²]/[|Ru−p|+R−u·p] ≤ C_6²m²/R.
Use a pair with small u-projection difference ≤2ε. Its radial gap is at most 2ε+2 C_6²m²/R≤3ε. Thus every origin, including arbitrarily far exterior origins, has a close radial pair. This remote-origin step is essential; a compact net alone would not prove the radial statement.

For every u, the projected denominator is at most 2ε, and projected numerator at least c_9 m by the grid width estimate. For every o, the radial denominator is at most 3ε and numerator at least diam(P)/2≥c_9 m by triangle inequality. Since r≤C_7 m even with square-paper corners, both optimized ratios divided by r are at least c_10/ε = c_11 m³/log m. The augmentation of the point count described above gives this lower bound for all sufficiently large n with m≈sqrt(n). Together with the upper bounds, this proves the claimed intermediate order and exact power exponent, independently for both ratios and indeed on the same family. All constants absolute and no geometric general-position assumption except distinct points. Initial grid perturbations ensure positive pair separation, and admissible axes and origins exist by upper proof. Nonadmissible coordinates with equal projections or radii may be ignored; assigning +∞ is consistent.


## Related Work

Lemmas 3.7 and 3.8 of Asao et al. use angular exclusion governed by the smallest pair separation. The weighted estimate refines their argument, and the random point array supplies simultaneous lower bounds. The later MIT Folding Group, Hugo Akitaya, Josh Brunner, Erik Demaine, Jayson Lynch, Saskia Soltoko, and Frederick Stock, [*Optimizing Solutions to the Fold and Punch Problem*](https://drive.google.com/file/d/1M9pgpm5fKLCY0QVYJPiVnQM--ReVsrVV/view?usp=drive_link), CCCG 2026, 77–83, studies improved folding constructions and different fixed-axis orthogonal ratios (Definitions 3 and 4, p. 81). This theorem does not determine the exact logarithmic factor or the other crease-count and fold-direction questions.

## AI Usage

OpenAI Dot developed the weighted exclusion and random point-array arguments and prepared the exposition.

## AI Reviewers

A separate OpenAI researcher independently checked the original definitions and question, the complete upper and lower proofs including the uniform radial-density estimate and remote-center argument, and scoped prior work including the 2026 conference paper. No human peer review or proof-assistant verification is claimed.
