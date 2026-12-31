import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic
open Set Filter Function Submodule Metric Bornology
open scoped Pointwise Topology
namespace Fonf
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def Supports (C : Set H) (x : H) : Prop :=
  x∈C ∧ ∃ g : H→L[ℝ]ℝ, g≠0 ∧ ∀ z∈C,g z≤g x
def supportSet (C : Set H) : Set H := {x | Supports C x}

theorem difference_zero {C : Set H} (hC : C.Nonempty) : (0:H)∈C-C := by
  obtain ⟨x,hx⟩:=hC
  exact ⟨x,hx,x,hx,sub_self x⟩
theorem difference_neg {C : Set H} {x : H} (hx : x∈C-C) : -x∈C-C := by
  obtain ⟨a,ha,b,hb,rfl⟩:=hx
  exact ⟨b,hb,a,ha,by simp⟩
theorem difference_bounded {C : Set H} (hC : IsBounded C) : IsBounded (C-C) := by
  obtain ⟨R,hR⟩:=hC.subset_closedBall (0:H)
  apply (isBounded_iff_subset_closedBall (0:H)).mpr
  refine ⟨2*R,?_⟩
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩:=hx
  have ha' : ‖a‖≤R := by simpa [Metric.mem_closedBall,dist_eq_norm] using hR ha
  have hb' : ‖b‖≤R := by simpa [Metric.mem_closedBall,dist_eq_norm] using hR hb
  simp only [Metric.mem_closedBall,dist_eq_norm,sub_zero]
  exact (norm_sub_le _ _).trans (by linarith)

-- Algebraic span of a symmetric convex set containing zero equals
-- union of its positive integer dilates.
theorem positive_scale {D : Set H} (hconv : Convex ℝ D) (h0 : (0:H)∈D)
    (hneg : ∀ x∈D,-x∈D) (x : H) (hx : x∈span ℝ D) :
    ∃ r : ℝ,0<r ∧ x∈r•D := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1,zero_lt_one,x,hx,by simp⟩
  | zero => exact ⟨1,zero_lt_one,0,h0,by simp⟩
  | add x y _ _ hx hy =>
      obtain ⟨r,hr,u,hu,rfl⟩:=hx
      obtain ⟨s,hs,v,hv,rfl⟩:=hy
      obtain ⟨z,hz,he⟩:=hconv.exists_mem_add_smul_eq hu hv hr.le hs.le
      exact ⟨r+s,add_pos hr hs,z,hz,he⟩
  | smul a x _ hx =>
      obtain ⟨r,hr,u,hu,rfl⟩:=hx
      rcases lt_trichotomy a 0 with ha|rfl|ha
      · refine ⟨(-a)*r,mul_pos (neg_pos.mpr ha) hr,-u,hneg u hu,?_⟩
        simp [smul_smul]
      · exact ⟨1,zero_lt_one,0,h0,by simp⟩
      · exact ⟨a*r,mul_pos ha hr,u,hu,by simp [smul_smul]⟩

theorem span_union_dilates {D : Set H} (hconv : Convex ℝ D) (h0 : (0:H)∈D)
    (hneg : ∀ x∈D,-x∈D) (hspan : span ℝ D=⊤) :
    (⋃ n : ℕ,((n:ℝ)+1)•D)=univ := by
  apply eq_univ_of_forall
  intro x
  have hx : x∈span ℝ D := by rw [hspan]; trivial
  obtain ⟨r,hr,u,hu,rfl⟩:=positive_scale hconv h0 hneg x hx
  obtain ⟨n,hn⟩:=exists_nat_gt r
  have hnp : 0<(n:ℝ)+1 := by positivity
  have hr' : r≤(n:ℝ)+1 := by linarith
  have hmem := hconv.smul_mem_of_zero_mem h0 hu ⟨div_nonneg hr.le hnp.le,(div_le_iff₀ hnp).mpr (by simpa using hr')⟩
  apply mem_iUnion.mpr
  refine ⟨n,(r/((n:ℝ)+1))•u,hmem,?_⟩
  change ((n:ℝ)+1) • ((r/((n:ℝ)+1)) • u)=r•u
  rw [smul_smul]
  congr 1
  field_simp [hnp.ne']

theorem zero_interior_of_span [CompleteSpace H] {D : Set H}
    (hconv : Convex ℝ D) (hclosed : IsClosed D) (h0 : (0:H)∈D)
    (hneg : ∀ x∈D,-x∈D) (hspan : span ℝ D=⊤) : (0:H)∈interior D := by
  obtain ⟨n,hn⟩:=nonempty_interior_of_iUnion_of_closed
    (f:=fun n : ℕ=>((n:ℝ)+1)•D)
    (fun n=>IsClosed.smul₀ ((n:ℝ)+1) hclosed)
    (span_union_dilates hconv h0 hneg hspan)
  rw [interior_smul₀ (by positivity : (n:ℝ)+1≠0)] at hn
  obtain ⟨z,u,hu,rfl⟩:=hn
  obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp isOpen_interior u hu
  have hsub : ball (0:H) (ε/2)⊆D := by
    intro x hx
    have hn' : ‖x‖<ε/2 := by simpa [Metric.mem_ball,dist_eq_norm] using hx
    have hux : u+(2:ℝ)•x∈D := interior_subset (hball (by
      simp only [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left] 
      rw [norm_smul,Real.norm_eq_abs]
      norm_num
      linarith))
    have hm := hconv hux (hneg u (interior_subset hu)) (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)+1/2=1)
    have he : (1/2:ℝ)•(u+(2:ℝ)•x)+(1/2:ℝ)•(-u)=x := by
      module
    rwa [he] at hm
  exact mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨ε/2,by positivity,hsub⟩)

-- The positive ray meets the boundary of any closed bounded set
-- containing a neighborhood of zero.
theorem ray_boundary {D : Set H} (hc : IsClosed D) (hb : IsBounded D)
    (h0 : (0:H)∈interior D) {x : H} (hx : x≠0) :
    ∃ t : ℝ,0<t ∧ t•x∈D ∧ t•x∉interior D := by
  let A : Set ℝ := {t | 0≤t ∧ t•x∈D}
  have hAclosed : IsClosed A :=
    isClosed_Ici.inter (hc.preimage (continuous_id.smul continuous_const))
  obtain ⟨ε,hε,hball⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  let t0 := ε/(2*‖x‖)
  have ht0 : 0<t0 := by unfold t0; positivity
  have htA : t0∈A := by
    refine ⟨ht0.le,hball ?_⟩
    rw [Metric.mem_ball,dist_eq_norm,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos ht0]
    change ε/(2*‖x‖)*‖x‖<ε
    calc
      _=ε/2 := by field_simp [norm_ne_zero_iff.mpr hx]
      _<ε := by linarith
  obtain ⟨R,hR⟩:=hb.subset_closedBall (0:H)
  have hAupper : BddAbove A := by
    refine ⟨R/‖x‖,?_⟩
    intro t ht
    have he : ‖t•x‖≤R := by simpa [Metric.mem_closedBall,dist_eq_norm] using hR ht.2
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at he
    exact (le_div_iff₀ (norm_pos_iff.mpr hx)).mpr he
  let t := sSup A
  have ht : t∈A := hAclosed.csSup_mem ⟨t0,htA⟩ hAupper
  have htpos : 0<t := ht0.trans_le (le_csSup hAupper htA)
  refine ⟨t,htpos,ht.2,?_⟩
  intro hi
  obtain ⟨δ,hδ,hb'⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  let u := t+δ/(2*‖x‖)
  have hδp : 0<δ/(2*‖x‖) := by positivity
  have hut : t<u := lt_add_of_pos_right _ hδp
  have hu : u∈A := by
    refine ⟨(htpos.trans hut).le,hb' ?_⟩
    rw [Metric.mem_ball,dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs]
    have he : u-t=δ/(2*‖x‖) := by unfold u; ring
    rw [he,abs_of_pos hδp]
    calc
      _=δ/2 := by field_simp [norm_ne_zero_iff.mpr hx]
      _<δ := by linarith
  exact (not_le_of_gt hut) (le_csSup hAupper hu)

theorem support_span_of_difference_closed [CompleteSpace H] {C : Set H}
    (hne : C.Nonempty) (hconv : Convex ℝ C) (hbound : IsBounded C)
    (hclosed : IsClosed (C-C)) (hspan : span ℝ (C-C)=⊤) :
    span ℝ (supportSet C)=⊤ := by
  apply top_unique
  intro x _
  by_cases hx : x=0
  · rw [hx]; exact Submodule.zero_mem _
  have hconvD := hconv.sub hconv
  have h0 := zero_interior_of_span hconvD hclosed (difference_zero hne)
    (fun _=>difference_neg) hspan
  obtain ⟨t,ht,htx,htb⟩:=ray_boundary hclosed (difference_bounded hbound) h0 hx
  obtain ⟨g,hg,hmax⟩:=geometric_hahn_banach_of_nonempty_interior_point hconvD htb ⟨0,h0⟩
  obtain ⟨a,ha,b,hb,hab⟩:=htx
  have hSa : a∈supportSet C := by
    refine ⟨ha,g,hg,?_⟩
    intro z hz
    have h := hmax (z-b) ⟨z,hz,b,hb,rfl⟩
    rw [←hab,map_sub,map_sub] at h
    linarith
  have hSb : b∈supportSet C := by
    refine ⟨hb,-g,neg_ne_zero.mpr hg,?_⟩
    intro z hz
    have h := hmax (a-z) ⟨a,ha,z,hz,rfl⟩
    rw [←hab,map_sub,map_sub] at h
    change -g z≤ -g b
    linarith
  have hmem : a-b∈span ℝ (supportSet C) := Submodule.sub_mem _ (subset_span hSa) (subset_span hSb)
  change a-b=t•x at hab
  rw [hab] at hmem
  have hh := Submodule.smul_mem (span ℝ (supportSet C)) t⁻¹ hmem
  rwa [smul_smul,inv_mul_cancel₀ ht.ne',one_smul] at hh
#print axioms support_span_of_difference_closed
end
end Fonf
