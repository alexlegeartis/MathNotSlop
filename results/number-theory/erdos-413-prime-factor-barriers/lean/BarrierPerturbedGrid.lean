import BarrierRiemann
import BarrierRatioFloor
open Filter Topology MeasureTheory intervalIntegral
open scoped BigOperators
namespace OSP.Erdos413

theorem perturbed_right_riemann {α : Type*} {l : Filter α} (m : α → ℕ)
    (u : α → ℕ → ℝ) (err : α → ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (hm : Tendsto m l atTop) (he : Tendsto err l (𝓝 0))
    (hu : ∀ᶠ x in l, ∀ i ∈ Finset.range (m x), u x i ∈ Set.Icc (0:ℝ) 1 ∧
       dist (u x i) ((i+1:ℕ)/(m x:ℝ)) ≤ err x) :
    Tendsto (fun x => (∑ i ∈ Finset.range (m x), f (u x i)) / (m x:ℝ))
      l (𝓝 (∫ y in (0:ℝ)..1, f y)) := by
  let base (x : α) := (∑ i ∈ Finset.range (m x), f ((i+1:ℕ)/(m x:ℝ))) / (m x:ℝ)
  let pert (x : α) := (∑ i ∈ Finset.range (m x), f (u x i)) / (m x:ℝ)
  have HB : Tendsto base l (𝓝 (∫ y in (0:ℝ)..1, f y)) := (unit_right_riemann f hf).comp hm
  have HC : Tendsto (fun x => pert x-base x) l (𝓝 0) := by
    refine Metric.tendsto_nhds.2 ?_
    intro ε hε
    obtain ⟨d,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc (0:ℝ) 1) hf.continuousOn)
      (ε/2) (half_pos hε)
    have hsmall : ∀ᶠ x in l, err x < d := (tendsto_order.1 he).2 d hd
    filter_upwards [hsmall,hu,hm.eventually_gt_atTop 0] with x hex hux hmx
    have hmR : (0:ℝ)<m x := Nat.cast_pos.mpr hmx
    have hterm (i : ℕ) (hi : i ∈ Finset.range (m x)) :
        ‖f (u x i)-f ((i+1:ℕ)/(m x:ℝ))‖ ≤ ε/2 := by
      have hgrid : ((i+1:ℕ)/(m x:ℝ)) ∈ Set.Icc (0:ℝ) 1 :=
        ⟨by positivity, (div_le_iff₀ hmR).mpr (by simpa using
          (show ((i+1:ℕ):ℝ) ≤ m x by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)))⟩
      simpa only [dist_eq_norm] using (hδ _ (hux i hi).1 _
        hgrid ((hux i hi).2.trans_lt hex)).le
    rw [dist_zero_right]
    change ‖pert x-base x‖<ε
    unfold pert base
    rw [← sub_div, ← Finset.sum_sub_distrib, Real.norm_eq_abs, abs_div, abs_of_pos hmR,
      ← Real.norm_eq_abs]
    apply (div_lt_iff₀ hmR).mpr
    calc
      _ ≤ ∑ i ∈ Finset.range (m x), ‖f (u x i)-f ((i+1:ℕ)/(m x:ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range (m x), ε/2 := Finset.sum_le_sum hterm
      _ = (m x:ℝ)*(ε/2) := by simp
      _ < ε*(m x:ℝ) := by nlinarith
  have H := HB.add HC
  rw [add_zero] at H
  refine H.congr ?_
  intro x
  change base x+(pert x-base x)=pert x
  ring

#print axioms perturbed_right_riemann
end OSP.Erdos413
