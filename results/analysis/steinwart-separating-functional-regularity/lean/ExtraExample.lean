import Refute
import Mathlib.MeasureTheory.Function.LpOrder

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Steinwart.Example
noncomputable section

/-- Exact normalization on every level, including both sides of zero. -/
theorem H_norm_all_positive {r : ℝ} (hr : 0 < r) : ‖H r‖ = 2+r := by
  apply le_antisymm
  · have hh : ∀ᵐ x ∂μ, ‖H r x‖ ≤ 2+r := by
      filter_upwards [H_ae r] with x hx
      rw [hx]
      simpa [abs_of_pos hr] using h_bound r x
    simpa using Lp.norm_le_of_ae_bound (show 0 ≤ 2+r by linarith) hh
  · refine norm_lower_of_interval (H r) (2+r) 0 (min r (1/2)) le_rfl
      ((min_le_right _ _).trans (by norm_num)) (lt_min hr (by norm_num)) ?_
    filter_upwards [H_ae r] with x hx hi
    have h₁ := hi.2.trans_le (min_le_left r (1/2))
    have h₂ := hi.2.trans_le (min_le_right r (1/2))
    rw [hx]
    unfold h g
    rw [if_pos h₂,if_pos h₁,Real.norm_eq_abs,abs_of_neg (by linarith)]
    linarith

theorem H_norm_all_nonpos {r : ℝ} (hr : r ≤ 0) : ‖H r‖ = 1-r := by
  apply le_antisymm
  · have hh : ∀ᵐ x ∂μ, ‖H r x‖ ≤ 1-r := by
      filter_upwards [H_ae r, (ae_restrict_mem measurableSet_Icc :
          ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)] with x hx hi
      rw [hx]
      unfold h g
      rw [if_neg (not_lt_of_ge (hr.trans hi.1))]
      split <;> rw [sub_zero,Real.norm_eq_abs,abs_le] <;> constructor <;> linarith
    simpa using Lp.norm_le_of_ae_bound (show 0 ≤ 1-r by linarith) hh
  · refine norm_lower_of_interval (H r) (1-r) (1/2) 1 (by norm_num) le_rfl (by norm_num) ?_
    filter_upwards [H_ae r] with x hx hi
    rw [hx]
    unfold h g
    rw [if_neg (not_lt_of_ge hi.1.le),if_neg (not_lt_of_ge (hr.trans (by linarith [hi.1] : 0 ≤ x))),
      sub_zero,Real.norm_eq_abs,abs_of_nonneg (by linarith)]

theorem norm_formula_all (r : ℝ) :
    ‖H r‖ = if r ≤ 0 then 1-r else 2+r := by
  split
  · exact H_norm_all_nonpos ‹r ≤ 0›
  · exact H_norm_all_positive (lt_of_not_ge ‹¬r ≤ 0›)

theorem measurable_H_norm : Measurable (fun r => ‖H r‖) := by
  simp_rw [norm_formula_all]
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) (by fun_prop)

theorem joint_rep_measurable :
    Measurable (fun z : ℝ×ℝ => ‖H z.1‖⁻¹ * h z.1 z.2) := by
  have hg : Measurable (fun z : ℝ×ℝ => g z.2) := by
    unfold g
    exact Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const measurable_const
  have hi : Measurable (fun z : ℝ×ℝ => if z.2 < z.1 then (1:ℝ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const measurable_const
  exact ((measurable_H_norm.comp measurable_fst).inv).mul ((hg.sub measurable_fst).sub hi)

local instance : MeasurableSpace E := borel _
local instance : BorelSpace E := ⟨rfl⟩

theorem mass_cont : Continuous (fun f : E => ∫ x, f x ∂μ) := by
  simp_rw [← L1.integral_eq_integral,L1.integral_eq]
  exact L1.integralCLM.continuous

def boundedSet (n : ℕ) : Set E := {f | (∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ (n:ℝ)) ∧ ∫ x, f x ∂μ = 1}

theorem boundedSet_closed (n : ℕ) : IsClosed (boundedSet n) := by
  apply IsSeqClosed.isClosed
  intro F f hF hconv
  have hfMass : (∫ x, f x ∂μ) = 1 := by
    apply tendsto_nhds_unique (mass_cont.continuousAt.tendsto.comp hconv)
    have ht : (fun k => ∫ x, F k x ∂μ) = fun _ : ℕ => (1:ℝ) :=
      funext fun k => (hF k).2
    rw [Function.comp_def,ht]
    exact tendsto_const_nhds
  obtain ⟨ns,hns,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hconv).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂μ, ∀ k, 0 ≤ F (ns k) x ∧ F (ns k) x ≤ (n:ℝ) :=
    ae_all_iff.mpr (fun k => (hF (ns k)).1)
  refine ⟨?_,hfMass⟩
  filter_upwards [hall,hlim] with x hx hy
  exact ⟨ge_of_tendsto' hy (fun k => (hx k).1),le_of_tendsto' hy (fun k => (hx k).2)⟩

theorem B_borel : MeasurableSet B := by
  have heq : B = ⋃ n : ℕ, boundedSet n := by
    ext f
    constructor
    · intro hf
      obtain ⟨C,hC,hbound⟩ := density_bound hf
      obtain ⟨n,hn⟩ := exists_nat_gt C
      refine mem_iUnion.2 ⟨n,?_⟩
      refine ⟨?_,hf.2.1⟩
      filter_upwards [hf.1,hbound] with x hx hh
      exact ⟨hx,((le_abs_self _).trans hh).trans hn.le⟩
    · intro hf
      obtain ⟨n,hn⟩ := mem_iUnion.1 hf
      refine ⟨hn.1.mono fun _ h => h.1,hn.2,?_⟩
      apply memLp_top_of_bound (Lp.aestronglyMeasurable f) n
      filter_upwards [hn.1] with x hx
      simpa [Real.norm_of_nonneg hx.1] using hx.2
  rw [heq]
  exact MeasurableSet.iUnion (fun n => (boundedSet_closed n).measurableSet)

theorem G4 (P : Pairing) : MeasurableSet {f ∈ B | Gamma P f ∈ Ioo (-1) 1} := by
  have hm := (Gamma_cont P).domRestrict.measurable
  have hpre : MeasurableSet {f : B | Gamma P f ∈ Ioo (-1) 1} := hm measurableSet_Ioo
  have himg := (MeasurableEmbedding.subtype_coe B_borel).measurableSet_image' hpre
  convert himg using 1
  ext f
  simp <;> tauto

/-- Any oriented norm-one family with the same level sets is this one. This
    derives the source's uniqueness in this example from its level-span lemma. -/
theorem normalized_unique (P : Pairing) (hspan : (exFamily P).LevelSpan)
    (hdense : Dense (Submodule.span ℝ B : Set E))
    (r : ℝ) (hr : r ∈ Ioo (-1) 1) (w : E →L[ℝ] ℝ)
    (hw : ‖w‖ = 1) (hzero : ∀ f ∈ B, Gamma P f = r → w f = 0)
    (hneg : w left < 0) : w = DZ P r := by
  let D := exFamily P
  have hlo : ∀ s ∈ D.J, D.G left < s := by
    intro s hs
    change Gamma P left < s
    rw [left_level]
    exact hs.1
  have hsub : (Submodule.span ℝ (D.Level r) : Set E) ⊆ {x | w x = 0} := by
    intro x hx
    apply (show x ∈ w.ker from ?_)
    exact (Submodule.span_le.2 (fun y hy => hzero y hy.1 hy.2)) hx
  have hclosed : IsClosed {x | w x = 0} := isClosed_eq w.continuous continuous_const
  have hker := closure_minimal hsub hclosed
  rw [D.close_span_level left left_mem hlo hspan hdense r hr] at hker
  have hleft := (D.neg r hr left left_mem).2 (hlo r hr)
  have hn : D.Z r left ≠ 0 := hleft.ne
  let c := w left / D.Z r left
  have hc : 0 < c := div_pos_of_neg_of_neg hneg hleft
  have heq : w = c • D.Z r := by
    ext x
    let y := x - (D.Z r x / D.Z r left) • left
    have hy : D.Z r y = 0 := by
      dsimp [y]
      rw [map_sub,map_smul,smul_eq_mul]
      field_simp <;> ring
    have hyw : w y = 0 := hker hy
    dsimp [y] at hyw
    rw [map_sub,map_smul,smul_eq_mul] at hyw
    change w x = c * D.Z r x
    dsimp [c]
    apply (sub_eq_zero.mp hyw).trans
    ring
  have hnorm := congrArg norm heq
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,D.normOne r hr,mul_one,hw] at hnorm
  rw [heq,← hnorm,one_smul]
  rfl

end
end Steinwart.Example
