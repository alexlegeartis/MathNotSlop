import Induction
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
open Finset Set
open scoped BigOperators InnerProductSpace
noncomputable section
namespace BF
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E] [FiniteDimensional ℝ E]

def skeleton (s : Finset E) (k : ℕ) : Set E := {z | Sparse s k z}

theorem compact_skeleton (s : Finset E) (k : ℕ) : IsCompact (skeleton s k) := by
  let F := s.powerset.filter (fun t=>t.card≤k+1)
  have he : skeleton s k=⋃ t∈(F:Set (Finset E)),hull t := by
    ext z
    simp only [skeleton,mem_setOf_eq,Sparse,mem_iUnion,Finset.mem_coe,F,mem_filter,Finset.mem_powerset]
    tauto
  rw [he]; exact F.isCompact_biUnion (fun t ht=>compact_hull t)

theorem skeleton_nonempty {s : Finset E} (hs : s.Nonempty) (k : ℕ) : (skeleton s k).Nonempty := by
  obtain ⟨i,hi⟩:=hs
  exact ⟨i,{i},singleton_subset_iff.mpr hi,by simp,vertex_hull (mem_singleton_self _)⟩

theorem nearest_sparse {s : Finset E} (hs : s.Nonempty) (k : ℕ) (x : E) :
    ∃ z,Sparse s k z ∧ ∀ y,Sparse s k y → sq (x-z)≤sq (x-y) := by
  obtain ⟨z,hz,hmin⟩:=(compact_skeleton s k).exists_isMinOn (skeleton_nonempty hs k) (((continuous_const.sub continuous_id).norm.pow 2).continuousOn)
  exact ⟨z,hz,fun y hy=>hmin hy⟩

theorem dir_eq_vectorSpan {s : Finset E} {x : E} (hx : x∈hull s) : dir s x=vectorSpan ℝ (s:Set E) := by
  have hxa : x∈affineSpan ℝ (s:Set E) := convexHull_subset_affineSpan _ hx
  have H := vectorSpan_insert_eq_vectorSpan hxa
  rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert x (s:Set E)),Set.image_insert_eq,vsub_self,Submodule.span_insert_zero] at H
  exact H

theorem vertex_orth_affine {s : Finset E} {x z : E} (hz : z∈hull s)
    (horth : ∀ i∈s,⟪x-z,i-z⟫_ℝ=0) {y : E} (hy : y∈affineSpan ℝ (s:Set E)) :
    ⟪x-z,y-z⟫_ℝ=0 := by
  have hza : z∈affineSpan ℝ (s:Set E) := convexHull_subset_affineSpan _ hz
  have hdir : y-z∈dir s z := by
    rw [dir_eq_vectorSpan hz]
    exact vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hy hza
  obtain ⟨w,hw⟩:=(Submodule.mem_span_image_finset_iff_exists_fun' ℝ (v:=fun i:E=>i-z) (s:=s)).mp hdir
  rw [←hw,inner_sum]
  apply sum_eq_zero
  intro i hi; rw [real_inner_smul_right,horth i hi,mul_zero]

def CylinderSq (s : Finset E) (x : E) (R : ℝ) : Prop :=
    ∃ z∈hull s,sq (x-z)≤R ∧ ∀ y∈affineSpan ℝ (s:Set E),⟪x-z,y-z⟫_ℝ=0

-- At a closest sparse point, either it equals x, or its positive support
-- uses exactly k+1 vertices. Otherwise one could move toward every vertex.
theorem nearest_sparse_cylinder {s : Finset E} {k : ℕ} (hcard : k+1≤s.card) {x z : E} (hx : x∈hull s)
    (hz : Sparse s k z) (hmin : ∀ y,Sparse s k y → sq (x-z)≤sq (x-y)) :
    ∃ t⊆s,t.card=k+1 ∧ z∈hull t ∧ ∀ y∈affineSpan ℝ (t:Set E),⟪x-z,y-z⟫_ℝ=0 := by
  obtain ⟨t,ht,htc,hzt⟩:=hz
  by_cases he : z=x
  · obtain ⟨u,htu,hus,huc⟩ := Finset.exists_subsuperset_card_eq ht htc hcard
    subst z
    exact ⟨u,hus,huc,hull_mono htu hzt,fun y hy=>by simp⟩
  obtain ⟨w,hw⟩:=mem_hull_iff.mp hzt
  let U := supp t w
  have hUsub : U⊆t := supp_subset ..
  have hUsub' : U⊆s := hUsub.trans ht
  have hUz : z∈hull U := mem_hull_iff.mpr ⟨w,bary_supp hw⟩
  have hUc : U.card≤k+1 := le_trans (Finset.card_le_card hUsub) htc
  have hUcard : U.card=k+1 := by
    by_contra! hne
    have hlt : U.card<k+1 := lt_of_le_of_ne hUc hne
    have hall : ∀ i∈s,⟪x-z,i-z⟫_ℝ≤0 := by
      intro i hi
      let V := insert i U
      have hVs : V⊆s := insert_subset hi hUsub'
      have hVc : V.card≤k+1 := by dsimp [V]; have H := card_insert_le (a:=i) (s:=U); omega
      have hzV : z∈hull V := hull_mono (subset_insert i U) hUz
      have hn : Nearest V x z := ⟨hzV,fun y hy=>hmin y ⟨V,hVs,hVc,hy⟩⟩
      exact nearest_inner hn (vertex_hull (mem_insert_self _ _))
    obtain ⟨v,hv⟩:=mem_hull_iff.mp hx
    have hsd := bary_diff_sum (y:=z) hv.2.1 hv.2.2
    have hInner : sq (x-z)=∑ i∈s,v i*⟪x-z,i-z⟫_ℝ := by
      calc
        sq (x-z) = ⟪x-z,x-z⟫_ℝ := (inner_self_sq _).symm
        _ = ⟪x-z,∑ i∈s,v i•(i-z)⟫_ℝ := by rw [hsd]
        _ = _ := by rw [inner_sum]; simp only [real_inner_smul_right]
    have H := sum_nonpos (fun i hi=>mul_nonpos_of_nonneg_of_nonpos (hv.1 i hi) (hall i hi))
    have heq : sq (x-z)=0 := le_antisymm (hInner.symm ▸ H) (sq_nonneg' _)
    exact he (sub_eq_zero.mp (sq_eq_zero.mp heq)).symm
  have hn : Nearest t x z := ⟨hzt,fun y hy=>hmin y ⟨t,ht,htc,hy⟩⟩
  exact ⟨U,hUsub',hUcard,hUz,fun y hy=>vertex_orth_affine hUz (nearest_support_inner hn hw) hy⟩

theorem simplex_cylinder {s : Finset E} {n k : ℕ} (hcard : s.card=n+1) (hk : k≤n)
    {x : E} (hx : x∈hull s) {R : ℝ} (hR : ∀ i∈s,sq i≤R) :
    ∃ t⊆s,t.card=k+1 ∧ CylinderSq t x (A n k*(R-sq x)) := by
  obtain ⟨y,hy,hybound⟩:=pointwise (E:=E) n s hcard k hk x hx R hR
  obtain ⟨z,hz,hmin⟩:=nearest_sparse (hull_nonempty_finset hx) k x
  obtain ⟨t,ht,htc,hzt,hortho⟩:=nearest_sparse_cylinder (by omega) hx hz hmin
  exact ⟨t,ht,htc,z,hzt,le_trans (hmin y hy) hybound,hortho⟩

-- Carathéodory's theorem is already proved in Mathlib, including affine independence.
theorem source_cylinder {X : Set E} {d r : ℕ} (hd : Module.finrank ℝ E=d) (hr : 0 < r) (hrd : r≤d)
    (hsize : ∃ u : Finset E,(u:Set E)⊆X ∧ r≤u.card) (hX : ∀ v∈X,sq v≤1)
    {x : E} (hx : x∈convexHull ℝ X) :
    ∃ t : Finset E,(t:Set E)⊆X ∧ t.card=r ∧ CylinderSq t x (A d (r-1)) := by
  let s := Caratheodory.minCardFinsetOfMemConvexHull hx
  have hsX : (s:Set E)⊆X := Caratheodory.minCardFinsetOfMemConvexHull_subseteq hx
  have hxs : x∈hull s := Caratheodory.mem_minCardFinsetOfMemConvexHull hx
  have hsN := hull_nonempty_finset hxs
  have hInd := Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hx
  have hsD : s.card≤d+1 := by
    have H := hInd.card_le_finrank_succ
    have H' := Submodule.finrank_le (R:=ℝ) (M:=E) (vectorSpan ℝ (Set.range ((↑):s→E)))
    rw [hd] at H'
    have H'' : Fintype.card s=s.card := Fintype.card_coe _
    rw [H''] at H
    omega
  by_cases H : s.card≤r
  · obtain ⟨u,hu,huc⟩:=hsize
    obtain ⟨t,hst,htsub,htc⟩:=Finset.exists_subsuperset_card_eq (Finset.subset_union_left (s₂:=u)) H (le_trans huc (Finset.card_le_card (Finset.subset_union_right (s₁:=s))))
    have htX : (t:Set E)⊆X := by intro v hv; rcases mem_union.mp (htsub hv) with hv|hv; exact hsX hv; exact hu hv
    refine ⟨t,htX,htc,x,hull_mono hst hxs,?_,fun y hy=>by simp⟩
    rw [sub_self]; change ‖(0:E)‖^2≤A d (r-1)
    simpa using A_nonneg (n:=d) (k:=r-1) (by omega)
  · let n := s.card-1
    have hn0 : 0 < n := by omega
    have hnd : n≤d := by omega
    have hsc : s.card=n+1 := by have := card_pos.mpr hsN; omega
    obtain ⟨t,ht,htc,z,hz,hcost,hor⟩:=simplex_cylinder hsc (k:=r-1) (by omega) hxs (R:=1) (fun v hv=>hX v (hsX hv))
    have hR : 0≤1-sq x := residual_nonneg hxs (fun v hv=>hX v (hsX hv))
    have h1 := mul_le_mul_of_nonneg_right (A_mono hn0 hnd (show r-1≤n by omega)) hR
    have h2 : A d (r-1)*(1-sq x)≤A d (r-1) := by
      have hc := A_nonneg (n:=d) (k:=r-1) (by omega)
      nlinarith [mul_nonneg hc (sq_nonneg' x)]
    exact ⟨t,fun v hv=>hsX (ht hv),by omega,z,hz,le_trans hcost (le_trans h1 h2),hor⟩

end BF
