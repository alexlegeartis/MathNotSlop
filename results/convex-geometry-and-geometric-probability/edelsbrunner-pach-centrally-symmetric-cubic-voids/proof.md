# Edelsbrunner–Pach (2023): cubic void complexity from translates of one centrally symmetric convex body
## 1. Fixed exposure grid

Write points as (q,z), q=(x,y) in R². Put S=sum_{r≥1}r^-2=ζ(2)<2, T=sum_{r≥1}r^-3=ζ(3)<2. For k,j≥0 define
γ_k=(Σ_{r≤k}r^-2, Σ_{r≤k}r^-3,0),
η_j=(0,-Σ_{r≤j}r^-2, Σ_{r≤j}r^-3),
with empty sums zero. Let γ∞ and η∞ their convergent limits. Write e_k=γ_{k+1}−γ_k, E_k=[γ_k,γ_{k+1}] (viewed in xy at z=0). For j,k≥1 set
t_j=1−(j+1)^-3,
v_{jk}=η_j+γ_k+t_j e_k.
Define F=conv closure of {γ_k:k≥0}∪{v_{jk}:j,k≥1}. This is compact, contained in the Minkowski sum of the closed convex hulls of the two convergent paths. Let P0=π(F) for horizontal projection π. Its x range [0,S], y range [-S,T]. In direction n_k=(-1/(k+1),1) the upper exposed face of P0 is exactly E_k for each finite k≥1: increments of γ have positive n_k dot product for r<k+1, zero for r=k+1, negative for r>k+1; the η_j projections lower the dot product by Σ_{r≤j}r^-2≥1. Thus only γ_k and γ_{k+1} are exposed generators and their segment is present.

For j,k≥1 the functional ν_{jk}=(-1/(k+1),1,j+1/2) strictly selects the η_j row: its dot product with η_r−η_{r−1} is (j+1/2−r)/r³, positive up to r=j, negative afterwards. The γ exposed set remains E_k. Consequently the exposed face of F for ν_{jk} is exactly the singleton v_{jk}. Indeed v_{jk} is the only generator in the maximizing row and edge, since 0<t_j<1 and different γ edges have disjoint relative interiors; fixed j,k also have a strict gap against all other limiting row/edge indices by convergence and strictly decreasing sequences after their maxima. Equivalently first take continuous closures and apply the two exposed-face conditions independently. Its support height strictly exceeds h_{P0}(n_k), because ν_{jk}·η_j>0. We will preserve these exposed points in one larger universal envelope independent of all later taper-height choices.

Set b=(S,-4) in R² and P=conv(P0∪(b−P0)); central symmetry about b/2. Every point of b−P0 has x∈[0,S] and y≤−4+S<−2, hence n_k dot product <−2 while h_{P0}(n_k)≥0. Thus the n_k exposed face of P stays exactly E_k; h_P(n_k)=h_{P0}(n_k). Define the fixed compact convex envelope
L=conv(F∪(P×[-6,0])).
For ν_{jk}, the slab's support value is h_P(n_k) because its z coefficient is positive, strictly below h_F(ν_{jk}); hence
L∩(η_j+E_k)={v_{jk}}.                        (1)
Also P0×{0} is in L.

## 2. Choose all scales before defining K

Partition the positive even indices k=2,4,6,... into successive blocks I_m of m indices for m=2,3,... (the unused m=1 block need not exist). No two active edges have common endpoints. For each m let J_m={4m,4m+1,...,5m−1}. The t_j of this set are distinct, and t_j>1−1/(32m). For each k∈I_m select pairwise disjoint relatively open intervals U_{jk} of E_k around γ_k+t_j e_k for j∈J_m, all lying where the segment coordinate t>1−1/(16m). Compactness of L and (1) imply δ_m>0 such that, for every j∈J_m and k∈I_m,
(q,z)∈L−η_j, q∈E_k, |z|≤δ_m  ⇒  q∈U_{jk}.      (2)
Proof: if no such δ exists, take z_l→0 and q_l in the compact set E_k\U_{jk}; a subsequence converges to a point contradicting (1). There are finitely many j,k in each block. This estimate uses the fixed L, not the as yet undefined K; no circular scale choice.

Choose H_m>0 so small that H_m<min(1/m, 4δ_m). Assign heights h_k=H_m at the left endpoint vertex γ_k of each active edge k∈I_m and h_{k+1}=0 at its right endpoint; all other h_k=0. Active edges are even and disjoint, so no conflict. Heights→0, ≤1. Let
K_+ = conv closure( F ∪ (P0×{0}) ∪ {γ_k−h_k e_z:k≥0}).
Here e_z denotes vertical unit vector, not edge e_k. Put a=(b,-4)=(S,-4,-4) and
K=conv(K_+∪(a−K_+)).
Then K is compact convex centrally symmetric about a/2. It has nonempty interior: P0 contains the noncollinear projected vertices γ_0, γ_1, γ_2, hence P0×{0} has planar interior, and F contains a point v_{1,1} at z=1. K⊂L: K_+ lies in L, and the reflected part projects in b−P0⊂P with z∈[-4−T,-3]⊂[-6,0]. In particular every v_{jk} survives with the same unique exposed-plane property (1).

For active k∈I_m, the n_k exposed face of K is exactly the triangular face
D_k={(γ_k+t e_k,z):0≤t≤1, -H_m(1−t)≤z≤0}.        (3)
In this notation γ and e already have z=0. Only γ_k, γ_{k+1} are exposed vertices of πF and of P0 under n_k, so the z=0 edge appears. F contributes exactly the z=0 γ edge because j≥1 rows have strictly smaller projected support. Among downward vertices precisely the two endpoints lie in the exposed plane, with assigned heights H_m and0. The reflected part has strictly smaller n_k support, as shown for b−P0. These statements also hold after closure by vertex sequence convergence. Thus (3) follows by taking convex hull. Its opposite face is a−D_k. Each v_{jk} vertical segment down to (πv_{jk},0) is contained in K_+ by construction of P0×{0}. This ensures actual intersections, not mere upper contacts.

## 3. N=3m translates, cubic number of maximal triangles

Fix m≥2. Write H=H_m, a_i=-iH/(8m), i=1,...,m. Take
A_i=K+a_i e_z, B_j=K−η_j (j∈J_m).
For each k∈I_m translate K to C_k so its back face a−D_k is placed in the same vertical supporting plane through E_k as the front face of A_i, with horizontal interval extending from γ_k+¼e_k to γ_k+5/4 e_k and vertical lower edge z=−H/4. The explicit translating vector is
c_k=2γ_k+(5/4)e_k−a−(H/4)e_z.
Indeed the point of a−D_k with original edge parameter s maps to γ_k+(5/4−s)e_k at vertical lower height −H/4; its height range is H(1−s). In the new coordinate t=5/4−s the back face is
D'_k={(γ_k+t e_k,z):1/4≤t≤5/4, -H/4≤z≤H(t−1/2)}.     (4)
Since K and C_k lie on opposite sides of this shared supporting plane, for all i
A_i∩C_k=(D_k+a_i e_z)∩D'_k.                  (5)
In particular this intersection projects into E_k and lies at elevations -H/4≤z≤0. Since all active E_k are disjoint, A_i cannot meet C_k and C_l simultaneously when k≠l (within their respective pairwise intersections).

For every i,j,k the point
p_{ijk}=γ_k+t_j e_k+a_i e_z
belongs to A_i∩B_j∩C_k. For A_i it lies on the top edge of (3). For C_k use (4), t_j>1−1/(32m)>1/2 and a_i∈[-H/8,0]⊂[-H/4,H(t_j−1/2)]. For B_j use the vertical segment of K_+ below v_{jk}, which after translation −η_j contains the vertical segment below γ_k+t_j e_k from z=0 down to −η_j^z≤−1, while a_i≥−H/8>−1.

Every such triple is inclusion-maximal in the nerve. In fact (5) confines any common point to z∈[-H/4,0] and q∈E_k. For B_j, since K⊂L and H/4<δ_m, (2) confines its projected q to U_{jk}. No second B_{j'} can contain it because the U_{jk} are disjoint. No second C_l can contain it by disjointness of E_k and E_l. Finally for all q∈U_{jk}, its edge parameter t>1−1/(16m), so the front face height interval of A_i at q is [a_i−H(1−t),a_i], length strictly below H/(16m). These intervals are disjoint for distinct i because the spacing of a_i is H/(8m). Hence no second A_l can contain it. All 3m translates are distinct: A translations are purely vertical small negative; B have horizontal y in [1,S], vertical height ≤−1; C have horizontal y≥4, and x coordinates strictly increasing with k.

## 4. Nerve count

Let Nrv be the nerve of these 3m compact convex sets. It contains m³ distinct maximal two-dimensional simplices (the triples A_i,B_j,C_k). Let W be their real chain span. Since no one of them is a face of a three-simplex, W∩im ∂_3={0}; no boundary of a three-chain has a coefficient on any of these triangles. The edge chain space has dimension at most binom(3m,2), so
β₂(Nrv)≥dim(W∩ker ∂₂)≥m³−binom(3m,2).
By the nerve theorem for finite compact convex sets and Alexander duality in S³, the number of bounded complement components of their union equals β₂(Nrv). For the local contractibility required by the standard duality statement: at any point in this finite union, a sufficiently small Euclidean ball meets only members containing that point; the resulting intersection with the union is star-shaped about that point. The union is compact, so the component containing infinity is exactly the unbounded complement component.

Thus N=3m translates of the *one* fixed symmetric K have Ω(m³)=Ω(N³) voids. For intermediate N add at most two translates far away from all existing voids and union. The universal O(N³) bound is already given by Kovalev and ACDG Corollary8, or by the same nerve inequality β₂≤dim C₂≤binom(N,3). This closes the whole 2023 question affirmatively. After translating K to its symmetry center it is also the unit ball of a norm, so its Čech complexes attain cubic second Betti number; no smoothness claim.
