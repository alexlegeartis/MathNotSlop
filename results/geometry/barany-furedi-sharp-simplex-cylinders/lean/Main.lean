import RegularGeometry
import Mathlib.Topology.MetricSpace.HausdorffDistance
open Finset Set
open scoped BigOperators InnerProductSpace
noncomputable section
namespace BF
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E] [FiniteDimensional ℝ E]

-- This identification uses the usual union of all k-dimensional faces
-- when s is an affinely independent simplex; lower-dimensional faces are included.
theorem skeleton_exact_faces {s : Finset E} {k : ℕ} (hk : k+1≤s.card) {z : E} :
    z∈skeleton s k ↔ ∃ t⊆s,t.card=k+1 ∧ z∈hull t := by
  constructor
  · rintro ⟨t,ht,htc,hz⟩
    obtain ⟨u,htu,hus,huc⟩:=Finset.exists_subsuperset_card_eq ht htc hk
    exact ⟨u,hus,huc,hull_mono htu hz⟩
  · rintro ⟨t,ht,htc,hz⟩; exact ⟨t,ht,htc.le,hz⟩

theorem infDist_eq_nearest {s : Finset E} (hs : s.Nonempty) {k : ℕ} {x z : E}
    (hz : Sparse s k z) (hmin : ∀ y,Sparse s k y → sq (x-z)≤sq (x-y)) : Metric.infDist x (skeleton s k)=‖x-z‖ := by
  apply le_antisymm
  · simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x:=x) (show z∈skeleton s k from hz)
  · apply (Metric.le_infDist (skeleton_nonempty hs k)).2
    intro y hy
    rw [dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hmin y hy)

-- Main pointwise estimate, now stated with the actual metric infimum.
theorem pointwise_infDist {s : Finset E} {n k : ℕ} (hcard : s.card=n+1) (hk : k≤n)
    {x : E} (hx : x∈hull s) {R : ℝ} (hR : ∀ i∈s,sq i≤R) :
    Metric.infDist x (skeleton s k)^2≤A n k*(R-sq x) := by
  obtain ⟨y,hy,hbound⟩:=pointwise (E:=E) n s hcard k hk x hx R hR
  obtain ⟨z,hz,hmin⟩:=nearest_sparse (hull_nonempty_finset hx) k x
  rw [infDist_eq_nearest (hull_nonempty_finset hx) hz hmin]
  exact le_trans (hmin y hy) hbound

-- Full equality classification at positive distance, using the usual
-- equal-edge sphere-inscribed definition, with full-dimensionality explicit.
theorem pointwise_equality {s : Finset E} {n k : ℕ} (hcard : s.card=n+1) (hk : 0<k) (hkn : k<n)
    {x : E} (hx : x∈hull s) (hfull : affineSpan ℝ (s:Set E)=⊤)
    (hR : ∀ i∈s,sq i≤1) (hpos : 0<Metric.infDist x (skeleton s k)) :
    (Metric.infDist x (skeleton s k)^2=A n k*(1-sq x)) ↔ x=0 ∧ RegularShape s n := by
  have hres := residual_nonneg hx hR
  have hr : 0<1-sq x := by
    have H := pointwise_infDist hcard hkn.le hx hR
    by_contra! h
    have he : 1-sq x=0 := le_antisymm h hres
    rw [he,mul_zero] at H
    exact (not_le_of_gt (sq_pos_of_pos hpos)) H
  rw [←equality_shape_iff hcard hk hkn hx hfull hR hr]
  obtain ⟨z,hz,hmin⟩:=nearest_sparse (hull_nonempty_finset hx) k x
  rw [infDist_eq_nearest (hull_nonempty_finset hx) hz hmin]
  constructor
  · intro H y hy; rw [←H]; exact hmin y hy
  · intro H; apply le_antisymm
    · obtain ⟨y,hy,hyb⟩:=pointwise (E:=E) n s hcard k hkn.le x hx 1 hR
      exact le_trans (hmin y hy) hyb
    · exact H z hz

-- 1988, Lemma 2 formulation. r counts vertices, not face dimensions.
def radius (d r : ℕ) : ℝ := Real.sqrt (((d:ℝ)-(r:ℝ)+1)/((d:ℝ)*(r:ℝ)))

theorem radius_formula {d r : ℕ} (hr : 0<r) (hrd : r≤d) : A d (r-1)=((d:ℝ)-(r:ℝ)+1)/((d:ℝ)*(r:ℝ)) := by
  unfold A
  rw [Nat.cast_sub (show 1≤r by omega),Nat.cast_one]
  have he : (r:ℝ)-1+1=(r:ℝ) := by ring
  rw [he]
  congr 1 <;> ring

def CylinderAt (t : Finset E) (x : E) (ρ : ℝ) : Prop :=
    ∃ z∈hull t,‖x-z‖≤ρ ∧ ∀ y∈affineSpan ℝ (t:Set E),⟪x-z,y-z⟫_ℝ=0

def Covers (d r : ℕ) (ρ : ℝ) : Prop :=
    ∀ X : Set (V d),(∃ u : Finset (V d),(u:Set (V d))⊆X ∧ r≤u.card) → (∀ v∈X,sq v≤1) →
      ∀ x∈convexHull ℝ X,∃ t : Finset (V d),(t:Set (V d))⊆X ∧ t.card=r ∧ CylinderAt t x ρ

theorem cylinder_cover {d r : ℕ} (hr : 0<r) (hrd : r≤d) : Covers d r (radius d r) := by
  classical
  intro X hsize hX x hx
  obtain ⟨t,ht,htc,z,hz,hcost,hortho⟩:=source_cylinder (E:=V d) (d:=d) (finrank_euclideanSpace_fin) hr hrd hsize hX hx
  refine ⟨t,ht,htc,z,hz,?_,hortho⟩
  rw [radius,←radius_formula hr hrd]
  exact Real.le_sqrt_of_sq_le hcost

theorem cylinder_optimal {d r : ℕ} (hr : 0<r) (hrd : r≤d) {ρ : ℝ} (h : Covers d r ρ) : radius d r≤ρ := by
  classical
  have hd : 0<d := by omega
  obtain ⟨s,hG,h0,hLow,_⟩:=euclidean_sharp d (r-1) hd (by omega)
  obtain ⟨t,ht,htc,z,hz,hρ,_⟩:=h (s:Set (V d)) ⟨s,subset_rfl,by rw [hG.1]; omega⟩ (fun v hv=>(hG.2.1 v hv).le) 0 h0
  have hSparse : Sparse s (r-1) z := ⟨t,fun v hv=>ht hv,by omega,hz⟩
  have H := hLow z hSparse
  rw [zero_sub,norm_neg] at hρ
  apply le_trans _ hρ
  rw [radius,←radius_formula hr hrd]
  exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _,H⟩

theorem exact_cylinder_radius {d r : ℕ} (hr : 0<r) (hrd : r≤d) :
    IsLeast {ρ : ℝ | 0≤ρ ∧ Covers d r ρ} (radius d r) :=
  ⟨⟨Real.sqrt_nonneg _,cylinder_cover hr hrd⟩,fun ρ hρ=>cylinder_optimal hr hrd hρ.2⟩

-- Bezdek–Lángi OP5: a ball centered in S and with interior disjoint from
-- its k-skeleton. The optimum is attained by a genuine full-dimensional simplex.
def Avoids (s : Finset E) (k : ℕ) (x : E) (ρ : ℝ) : Prop := Disjoint (Metric.ball x ρ) (skeleton s k)

theorem avoids_iff {s : Finset E} {k : ℕ} {x : E} {ρ : ℝ} : Avoids s k x ρ ↔ ∀ z,Sparse s k z → ρ≤‖x-z‖ := by
  rw [Avoids,Set.disjoint_left]
  constructor
  · intro h z hz
    by_contra! H
    exact h (show z∈Metric.ball x ρ from by rw [Metric.mem_ball,dist_comm,dist_eq_norm]; exact H) hz
  · intro h z hz hz'
    have H := h z hz'
    rw [Metric.mem_ball,dist_comm,dist_eq_norm] at hz
    exact (not_lt_of_ge H) hz

theorem skeleton_radius_upper {s : Finset E} {n k : ℕ} (hcard : s.card=n+1) (hk : k≤n)
    {x : E} (hx : x∈hull s) (hR : ∀ i∈s,sq i≤1) {ρ : ℝ} (ha : Avoids s k x ρ) : ρ≤Real.sqrt (A n k) := by
  obtain ⟨z,hz,hbound⟩:=pointwise (E:=E) n s hcard k hk x hx 1 hR
  apply le_trans (avoids_iff.mp ha z hz)
  apply Real.le_sqrt_of_sq_le
  change sq (x-z)≤A n k
  have h := A_nonneg hk
  nlinarith [mul_nonneg h (sq_nonneg' x)]

theorem skeleton_radius_attained {n k : ℕ} (hn : 0<n) (hk : k≤n) :
    ∃ s : Finset (V n),s.card=n+1 ∧ AffineIndependent ℝ (fun i:s=>(i:V n)) ∧ affineSpan ℝ (s:Set (V n))=⊤ ∧
      (∀ i∈s,sq i=1) ∧ (0:V n)∈hull s ∧ Avoids s k 0 (Real.sqrt (A n k)) := by
  classical
  obtain ⟨s,hG,h0,hL,_⟩:=euclidean_sharp n k hn hk
  refine ⟨s,hG.1,regular_affineIndependent hn hG,regular_full hn hG finrank_euclideanSpace_fin,hG.2.1,h0,avoids_iff.mpr ?_⟩
  intro z hz
  rw [zero_sub,norm_neg]
  exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _,hL z hz⟩

-- The endpoint observation in the paper does not need regularity.
theorem vertex_radius_sharp {s : Finset E} (h0 : (0:E)∈hull s) (hR : ∀ i∈s,sq i=1) :
    Metric.infDist (0:E) (skeleton s 0)=1 := by
  have hs := hull_nonempty_finset h0
  obtain ⟨z,hz,hmin⟩:=nearest_sparse hs 0 (0:E)
  rw [infDist_eq_nearest hs hz hmin,zero_sub,norm_neg]
  obtain ⟨t,ht,htc,hzt⟩:=hz
  have htne := hull_nonempty_finset hzt
  have hcard : t.card=1 := by have H := card_pos.mpr htne; omega
  obtain ⟨i,hi⟩:=card_eq_one.mp hcard
  subst t
  have H := hR i (ht (mem_singleton_self i))
  have he : z=i := by simpa [hull,convexHull_singleton] using hzt
  rw [he]
  unfold sq at H
  have hpos := norm_nonneg i
  nlinarith [sq_nonneg (‖i‖-1)]

-- OP5 is also valid when the simplex lies in a proper affine subspace of
-- the ambient d-dimensional ball. When k reaches its dimension, x itself
-- belongs to the skeleton.
theorem ambient_skeleton_radius_upper {s : Finset E} {d n k : ℕ} (hcard : s.card=n+1) (hnd : n≤d) (hkd : k≤d)
    {x : E} (hx : x∈hull s) (hR : ∀ i∈s,sq i≤1) {ρ : ℝ} (ha : Avoids s k x ρ) : ρ≤Real.sqrt (A d k) := by
  by_cases hk : k<n
  · have H := skeleton_radius_upper hcard hk.le hx hR ha
    exact le_trans H (Real.sqrt_le_sqrt (A_mono (show 0<n by omega) hnd hk.le))
  · have H := avoids_iff.mp ha x ⟨s,subset_rfl,by omega,hx⟩
    rw [sub_self,norm_zero] at H
    exact le_trans H (Real.sqrt_nonneg _)

end BF
#print axioms BF.pointwise
#print axioms BF.pointwise_infDist
#print axioms BF.pointwise_equality
#print axioms BF.cylinder_cover
#print axioms BF.cylinder_optimal
#print axioms BF.exact_cylinder_radius
#print axioms BF.skeleton_radius_upper
#print axioms BF.skeleton_radius_attained
#print axioms BF.euclidean_sharp
#print axioms BF.rigidity
#print axioms BF.regular_affineIndependent

#print axioms BF.vertex_radius_sharp
#print axioms BF.ambient_skeleton_radius_upper
