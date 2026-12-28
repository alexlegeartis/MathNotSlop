# Jordan decomposition for arbitrary Chebyshev pairs (2016)

## The problem

[Páles and Székelyné Radácsi (2016), §3, p. 8](https://arxiv.org/pdf/1607.04026v1#page=8) asked whether the local generalized variation condition for differences of two Chebyshev-convex functions is sufficient. The [2018 article, p. 614](https://files.ele-math.com/articles/jmi-12-46.pdf#page=10) retains this question. Their positive Chebyshev system definition assumes determinant positivity only, not continuity. Theorem 6 proves necessity.

## The exact theorem and proof

Let H be a nonempty open real interval and let ω=(ω_1,...,ω_n):H→R^n, n≥1, be such that
\[
 P(t_1,\ldots,t_n):=\det(\omega_i(t_j))_{i,j=1}^n>0
\]
for each t_1<...<t_n, and the same strict positivity holds for P_-(t_1,...,t_{n-1}) formed from ω_1,...,ω_{n-1}. For n=1 set P_-(empty)=1. No continuity is assumed. Define
\[
 D_u(t_1,\ldots,t_n)=
 \frac{\det\begin{pmatrix}
 \omega_1(t_1)&\cdots&\omega_1(t_n)\\
 \vdots&&\vdots\\
 \omega_{n-1}(t_1)&\cdots&\omega_{n-1}(t_n)\\
 u(t_1)&\cdots&u(t_n)
 \end{pmatrix}}{P(t_1,\ldots,t_n)}
\]
for any real-valued u on those points. This is the original [t_1,...,t_n;u]_ω. Define L_u(t_0,...,t_n) as the (n+1)-by-(n+1) determinant with all ω rows followed by u and ascending columns t_0<...<t_n. The function u is ω-convex if every such L_u≥0. For a finite partition a=t_0<...<t_m=b with m≥n, define
\[
 \Delta_i u=D_u(t_{i+1},\ldots,t_{i+n})-D_u(t_i,\ldots,t_{i+n-1}),
 \quad 0\le i\le m-n.
\]
The local variation is V_{[a,b]}^\omega(f)=sup over these partitions of Σ_i |Δ_i f|, exactly the source.

**Theorem.** A real f:H→R is the difference g−h of two ω-convex functions on H if and only if V_{[a,b]}^\omega(f)<∞ for every compact interval [a,b]⊂H with a<b. This is the full original sufficient direction, without adding continuity or complete-system assumptions.

Necessity is original Theorem 6; we include a direct proof below after the monotonicity lemma.

### 1. Signs and interpolation

Because P>0 there is a unique linear combination of ω_1,...,ω_n taking any n prescribed real values on an increasing n-tuple. For such combination w=Σ c_i ω_i, D_w(T)=c_n for every n-tuple T, while L_w=0 identically. Thus subtracting an interpolant changes all normalized divided differences by a common constant, preserving differences and convexity.

For a consecutive block t_0<...<t_n the generalized divided difference identity (also Wąsowicz 2006 Thm5 and original Páles–Radácsi Cor3) is
\[
 D_u(t_1,\ldots,t_n)-D_u(t_0,\ldots,t_{n-1})
 = \frac{P_-(t_1,\ldots,t_{n-1})}
 {P(t_1,\ldots,t_n)P(t_0,\ldots,t_{n-1})}
 L_u(t_0,\ldots,t_n).
\]
Proof: subtract from u its ω-interpolant on t_0,...,t_{n-1}, which preserves both sides. The remainder equals zero on these points and r on t_n. Then L_u=r P(t_0,...,t_{n-1}), and the remaining right-window D_u=r P_-(t_1,...,t_{n-1})/P(t_1,...,t_n). Formula follows. All prefactors positive; in particular each adjacent Δ_i u≥0 exactly when corresponding L_u≥0.

More generally if n-tuples A=(a_1<...<a_n), B=(b_1<...<b_n) obey a_j≤b_j, and u has L_u≥0 on all (n+1)-tuples of a set containing A and B, then D_u(A)≤D_u(B). Indeed change coordinates from A to B one at a time in decreasing coordinate order. Each nontrivial change u_j→v_j occurs while other coordinates are unchanged, strictly increasing tuples are preserved, and u_j<v_j appear adjacently at positions j,j+1 in the ascending (n+1)-point union. Subtract the interpolant on the old tuple. The remainder is zero there and r at v_j. For the new tuple it has last-row cofactor sign (-1)^{n+j} at position j, and for the union the same sign (-1)^{(n+1)+(j+1)}=(-1)^{n+j} at position j+1. The omitted minors are respectively the common positive prefix determinant and old positive full determinant. Therefore L≥0 implies D_new−D_old≥0. Sum these comparisons. This works at n=1 with the empty prefix.

Necessity: if f=g−h, then each Δ_i g, Δ_i h≥0. Hence Σ|Δ_i f|≤Σ(Δ_i g+Δ_i h)=D_{g+h}(last n points)−D_{g+h}(first n points). Choose n fixed points to the left of or ending at a, and n fixed points beginning at b or to its right, possible since H is open. Coordinatewise monotonicity bounds the last display by a fixed finite difference of D_{g+h} at these two outer tuples. Taking the supremum gives the necessary local finiteness.

### 2. Finite grid criterion: contiguous determinants suffice

Let S={t_0<...<t_m} be finite, m≥n. Suppose L_u≥0 on each consecutive (n+1)-point block. We show L_u≥0 on every increasing tuple U=(s_0<...<s_n) of S by induction on span (index of s_n minus index of s_0 in S). Span n is exactly the consecutive case. If span>n, choose a point z of S strictly between the endpoints that is missing from U. The union W=U∪{z} has n+2 ordered points. The determinants obtained by omitting the first and omitting the last points of W are linear forms L_first,L_last in values of u. In each, expand along the last row: coefficients alternate strictly in sign because all full minors P are positive. Coefficients at z therefore have opposite signs in L_first and L_last (its position shifts by exactly one). A positive linear combination M of these two forms cancels the coefficient of u(z). Both annihilate every ω_i, so M, supported on U, annihilates the n independent rows of the evaluations of ω_i on U. Their annihilator on this (n+1)-point set is one-dimensional, spanned by L_u(U). The coefficient of u(s_n) in M is strictly positive: it appears only in L_first, as the last column with positive cofactor. The same coefficient of L_u(U) is strictly positive. Consequently M is a positive scalar multiple of L_u(U). The two determinants in M have smaller span (one of the old endpoints is omitted in each), hence are nonnegative by induction. This proves the criterion. No continuity, nor lower prefixes, is required for this argument.

### 3. Exact splitting on a finite grid

Fix distinct anchors q_1<...<q_n in H. Let S be any finite ordered grid containing all anchors and at least n+1 points. Construct h_S by solving the triangular equations
\[
 \Delta_i h_S = (-\Delta_i f)_+=\max(-\Delta_i f,0),\qquad 0\le i\le m-n.
\]
For example, initially set h_S=0 on the first n points; at step i the value at t_{i+n} is the only new unknown. Its coefficient in Δ_i is P_-(t_{i+1},...,t_{i+n-1})/P(t_{i+1},...,t_{i+n})>0. Therefore each equation uniquely specifies that value. Subtract the ω-interpolant of h_S on the fixed anchors, which preserves all equations and leaves h_S(q_j)=0 for all j. Set g_S=f|_S+h_S. We have Δ_i h_S≥0 and Δ_i g_S=(Δ_i f)_+≥0. Sections 1 and 2 show that g_S,h_S are ω-convex on the finite set S, i.e. valid for every (n+1)-tuple, not merely adjacent blocks.

The construction uses both signs of the original contiguous differences and does not assert these exact local increments persist for arbitrary nonconsecutive triples or refined grids.

### 4. Local bounds independent of the finite grid

For each x∈H choose fixed a_x<b_x in H with all anchors and x strictly between a_x,b_x. Let V_x=V^\omega_{[a_x,b_x]}(f), finite by hypothesis. For x not an anchor define fixed sorted n-tuple T_x from q_1,...,q_{n-1},x (for n=1 just x), and define
\[
 B_x=V_x\,\frac{P(T_x)}{P_-(q_1,\ldots,q_{n-1})}.
\]
For x an anchor put B_x=0. All numbers finite nonnegative. Claim that every finite grid S containing x, anchors, and chosen a_x,b_x yields |h_S(x)|≤B_x by the construction in Section 3.

Indeed take consecutive grid block S∩[a_x,b_x]. Its first and last points are a_x,b_x, and it has at least n+1 points. Since this is a contiguous block in S, the same equations apply. The difference of D_{h_S} on the last and first n-point windows of the block telescopes:
\[
 0\le D_{h_S}(last)-D_{h_S}(first)
 =\sum_{i\text{ in block}}(-\Delta_i f)_+
 \le\sum_{i\text{ in block}}|\Delta_i f|
 \le V_x.
\]
Every n-tuple drawn from the block lies coordinatewise between those extreme windows. In particular D_{h_S}(q_1,...,q_n)=0 by anchor normalization, and D_{h_S}(T_x) lies in the same interval of width at most V_x. Thus |D_{h_S}(T_x)|≤V_x. Expanding D_{h_S}(T_x) along its last row, the only nonzero entry is h_S(x), with signed coefficient ±P_-(q_1,...,q_{n-1})/P(T_x). This gives the claimed pointwise bound. For anchors it follows directly from normalization. The argument does not bound h_S uniformly on all H and does not need such a bound.

### 5. Compactness on the entire arbitrary domain

Consider the compact product K=∏_{x∈H}[-B_x,B_x] in the product topology (Tychonoff's theorem, real compact intervals, including singleton factors). For every increasing (n+1)-tuple T⊂H impose two closed conditions L_h(T)≥0 and L_{f+h}(T)≥0 on h∈K. These are closed because linear combinations of finitely many coordinates, plus fixed f-values. Every finite list is feasible: let X be the finite set of points of H appearing in it. Form finite S consisting of X, anchors, and all chosen interval endpoints a_x,b_x for x∈X. If needed add arbitrary points of H so S has at least n+1 points. Apply Section 3 to S. For each x∈X, Section 4 bounds |h_S(x)|≤B_x; all constraints in the finite list hold by Section 2. Extend h_S|_X to an element of K by assigning zero on all other coordinates (including any auxiliary S-points not in X). Since the finite list uses only X, this extension satisfies it; zero belongs to each compact factor. Therefore the family of closed conditions has the finite intersection property. Compactness provides h satisfying all of them simultaneously. Put g=f+h. Then g and h are ω-convex on H and f=g−h. No continuity, density or countability assumption on H's function values has been added. QED.

## Exact variation on every compact interval

In the same compact product, additionally impose for every compact interval $[a,b]\subset H$ and every two partitions $Q,Q'$ of it, each with at least $n+1$ points,
\[
\sum_{i\text{ on }Q}\Delta_i(f+h)+\sum_{j\text{ on }Q'}\Delta_j h\le V^\omega_{[a,b]}(f).
\]
Each condition is closed and uses only finitely many coordinates. In proving the finite intersection property include all these partition points in $X$ and hence in $S$. On the common refinement $S\cap[a,b]$, the first $n$-window is coordinatewise no later than that of $Q$, and the last window no earlier. By monotonicity and telescoping, the sum on $Q$ for $g_S$ is at most the sum on the refinement. The same is true for $Q'$ and $h_S$. The sum of the two differences on the refinement equals $\sum_i|\Delta_i f|$ there, by the finite-grid construction, and is at most $V^\omega_{[a,b]}(f)$. Therefore all finite lists remain feasible, and compactness supplies a single pair satisfying every inequality. Taking the two independent partition suprema (all increments of the final functions are nonnegative) yields
\[
 V^\omega_{[a,b]}(g)+V^\omega_{[a,b]}(h)\le V^\omega_{[a,b]}(f).
\]
The reverse inequality is the triangle inequality. Equality thus holds on every compact subinterval simultaneously.

## Related Work

The classical polynomial Jordan theorem is recalled in the 2018 article. [Wąsowicz (2006), Theorem 5](https://doi.org/10.5486/PMD.2006.3279) and the original Corollary 3 provide adjacent determinant identities and monotonicity. [Moldovan (1958), Theorem 15](https://ictp.acad.ro/scm/journal/article/view/31) supplies earlier consecutive-point criteria for continuous interpolation classes. [Cristescu (2012), Theorem 3.2.3](https://doi.org/10.1007/978-3-0348-0249-9_11) proves a closely related generalized Jordan decomposition in her continuous-system setting, with finite positive-part splitting and extension from a dense set. The determinant-only argument above needs no continuity and no full tower of positive prefixes, so it directly settles the general question of Páles and Székelyné Radácsi. There is no novelty claim for the earlier covered cases.

## AI Usage and AI Reviewers

OpenAI Dot derived and wrote the proof. A different OpenAI Dot agent independently checked the source, mathematics, exact-variation strengthening, and scoped prior work. No human or formal verification is claimed.
