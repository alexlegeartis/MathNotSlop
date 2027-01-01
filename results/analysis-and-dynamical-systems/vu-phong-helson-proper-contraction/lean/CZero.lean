import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Instances.Int
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Tactic
open scoped ZeroAtInfty
open Filter Topology
namespace Helson
noncomputable section
abbrev C0 := C₀(ℤ, ℂ)
lemma vanish (g : C0) : Tendsto (fun n : ℤ => g n) cofinite (𝓝 0) := by
  simpa only [Filter.cocompact_eq_cofinite] using zero_at_infty g
def ofSeq (f : ℤ → ℂ) (h : Tendsto f cofinite (𝓝 0)) : C0 :=
  ⟨⟨f,continuous_of_discreteTopology⟩,by simpa only [Filter.cocompact_eq_cofinite] using h⟩
@[simp] lemma ofSeq_apply (f : ℤ→ℂ) (h) (n : ℤ) : ofSeq f h n=f n := rfl
lemma coord_le (g : C0) (n : ℤ) : ‖g n‖≤‖g‖ := by
  change ‖g.toBCF n‖ ≤ ‖g‖
  simpa only [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using g.toBCF.norm_coe_le_norm n
lemma norm_le {g : C0} {C : ℝ} (hC : 0≤C) (h : ∀ n : ℤ, ‖g n‖≤C) : ‖g‖≤C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hC).mpr h
noncomputable def coord (n : ℤ) : C0 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    {toFun:=fun g=>g n
     map_add':=fun _ _=>rfl
     map_smul':=fun _ _=>rfl} 1 (by intro g; simpa using coord_le g n)
@[simp] lemma coord_apply (n : ℤ) (g : C0) : coord n g=g n := rfl
def shiftSeq (n : ℤ) (g : C0) : C0 :=
  ofSeq (fun k => g (k+n)) ((vanish g).comp
    (show Tendsto (fun k : ℤ => k+n) cofinite cofinite from
      (show Function.Injective (fun k : ℤ => k+n) from fun i j h=>add_right_cancel h).tendsto_cofinite))
@[simp] lemma shiftSeq_apply (n k : ℤ) (g : C0) : shiftSeq n g k=g (k+n) := rfl
lemma shiftSeq_norm (n : ℤ) (g : C0) : ‖shiftSeq n g‖=‖g‖ := by
  apply le_antisymm
  · exact norm_le (norm_nonneg _) fun k=>coord_le g (k+n)
  · apply norm_le (norm_nonneg _)
    intro k
    simpa using coord_le (shiftSeq n g) (k-n)
noncomputable def shift (n : ℤ) : C0 ≃ₗᵢ[ℂ] C0 :=
  { toFun := shiftSeq n
    invFun := shiftSeq (-n)
    left_inv := fun g => by ext k; simp
    right_inv := fun g => by ext k; simp
    map_add' := fun g h => by ext k; rfl
    map_smul' := fun r g => by ext k; rfl
    norm_map' := shiftSeq_norm n }
@[simp] lemma shift_apply (n k : ℤ) (g : C0) : shift n g k=g (k+n) := rfl
@[simp] lemma shift_comp (n m : ℤ) (g : C0) : shift n (shift m g)=shift (n+m) g := by
  ext k; simp [add_assoc]
@[simp] lemma shift_zero (g : C0) : shift 0 g=g := by ext k; simp
lemma shift_coord_tendsto (g : C0) (k : ℤ) : Tendsto (fun n : ℤ => shift n g k) cofinite (𝓝 0) :=
  (vanish g).comp ((show Function.Injective (fun n : ℤ=>k+n) from fun _ _ h=>add_left_cancel h).tendsto_cofinite)
-- Finite cutoffs without invoking the dual of c0.
def cutoff (g : C0) (F : Finset ℤ) : C0 :=
  ofSeq (fun n => if n∈F then g n else 0) (by
    apply tendsto_const_nhds.congr'
    have H : ∀ᶠ n : ℤ in cofinite, n ∉ F := by
      change {n : ℤ | ¬ n ∉ F}.Finite
      simpa using F.finite_toSet
    exact H.mono fun n hn => by simp [hn])
@[simp] lemma cutoff_apply (g : C0) (F : Finset ℤ) (n : ℤ) :
    cutoff g F n = if n∈F then g n else 0 := rfl
lemma cutoff_approx (g : C0) {ε : ℝ} (hε : 0<ε) :
    ∃ F : Finset ℤ, ‖g-cutoff g F‖≤ε := by
  classical
  have H := Metric.tendsto_nhds.mp (vanish g) ε hε
  have Hf : {n : ℤ | ¬dist (g n) 0<ε}.Finite := H
  refine ⟨Hf.toFinset,norm_le hε.le ?_⟩
  intro n
  by_cases hn : n∈Hf.toFinset
  · change ‖g n - cutoff g Hf.toFinset n‖ ≤ ε
    rw [cutoff_apply,if_pos hn,sub_self,norm_zero]
    exact hε.le
  · have Hn : dist (g n) 0<ε := by simpa [Set.Finite.mem_toFinset] using hn
    change ‖g n - cutoff g Hf.toFinset n‖ ≤ ε
    rw [cutoff_apply,if_neg hn,sub_zero]
    simpa only [dist_zero_right] using Hn.le
end
end Helson
