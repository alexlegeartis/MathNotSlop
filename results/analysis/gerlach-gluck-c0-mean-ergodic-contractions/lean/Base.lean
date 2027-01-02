import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Topology.Instances.Nat
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
noncomputable section
open scoped ZeroAtInfty
open Filter Set Topology Finset
namespace GG

abbrev C0 (𝕜 : Type*) [RCLike 𝕜] := C₀(ℕ,𝕜)

variable {𝕜 : Type*} [RCLike 𝕜]

def ofSeq (f : ℕ → 𝕜) (h : Tendsto f atTop (𝓝 0)) : C0 𝕜 where
  toFun := f
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by rwa [Filter.cocompact_eq_cofinite,Nat.cofinite_eq_atTop]

@[simp] theorem ofSeq_apply (f : ℕ → 𝕜) (h) (i : ℕ) : ofSeq f h i = f i := rfl

theorem null (x : C0 𝕜) : Tendsto (fun i => x i) atTop (𝓝 0) := by
  have H := zero_at_infty x
  rwa [Filter.cocompact_eq_cofinite,Nat.cofinite_eq_atTop] at H

theorem coord_le (x : C0 𝕜) (i : ℕ) : ‖x i‖ ≤ ‖x‖ :=
  BoundedContinuousFunction.norm_coe_le_norm x.toBCF i

theorem norm_le_iff (x : C0 𝕜) (r : ℝ) : ‖x‖ ≤ r ↔ ∀ i, ‖x i‖ ≤ r :=
  BoundedContinuousFunction.norm_le_of_nonempty (f := x.toBCF)

def ev (i : ℕ) : C0 𝕜 →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun x => x i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (fun x => by simpa using coord_le x i)

@[simp] theorem ev_apply (i : ℕ) (x : C0 𝕜) : ev i x = x i := rfl

def e (𝕜 : Type*) [RCLike 𝕜] (j : ℕ) : C0 𝕜 :=
  ofSeq (fun i => if i=j then 1 else 0) (by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop j] with i hi
    simp [ne_of_gt hi])

@[simp] theorem e_apply (j i : ℕ) : e 𝕜 j i = if i=j then 1 else 0 := rfl

theorem norm_e (j : ℕ) : ‖e 𝕜 j‖ = 1 := by
  refine le_antisymm ((norm_le_iff _ _).mpr ?_) ?_
  · intro i
    by_cases h : i=j <;> simp [h]
  · simpa using coord_le (e 𝕜 j) j

def trunc (x : C0 𝕜) (N : ℕ) : C0 𝕜 :=
  ∑ j ∈ range N, x j • e 𝕜 j

@[simp] theorem trunc_apply (x : C0 𝕜) (N i : ℕ) :
    trunc x N i = if i<N then x i else 0 := by
  classical
  change ev i (trunc x N) = _
  simp [trunc, map_sum, map_smul, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq]

theorem trunc_norm (x : C0 𝕜) (N : ℕ) : ‖trunc x N‖ ≤ ‖x‖ := by
  rw [norm_le_iff]
  intro i
  by_cases h : i<N
  · simpa [h] using coord_le x i
  · simp [h]

theorem trunc_limit (x : C0 𝕜) : Tendsto (trunc x) atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro r hr
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (null x) (r/2) (by positivity))
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((norm_le_iff _ (r/2)).mpr ?_) (by linarith)
  intro i
  change ‖trunc x n i - x i‖ ≤ r/2
  by_cases hi : i<n
  · simp [hi,(show 0 ≤ r/2 by positivity)]
  · simpa [hi,dist_zero_right] using (hN i (hn.trans (Nat.le_of_not_gt hi))).le

def Pos (x : C0 𝕜) : Prop := ∀ i, 0 ≤ RCLike.re (x i) ∧ RCLike.im (x i) = 0

def Positive (T : C0 𝕜 →L[𝕜] C0 𝕜) : Prop := ∀ x, Pos x → Pos (T x)

def Avg (T : C0 𝕜 →L[𝕜] C0 𝕜) (N : ℕ) (x : C0 𝕜) : C0 𝕜 :=
  ((N : 𝕜)⁻¹) • ∑ n ∈ range N, (T ^ n) x

def MeanErgodic (T : C0 𝕜 →L[𝕜] C0 𝕜) : Prop :=
  ∀ x, ∃ h, Tendsto (fun N => Avg T N x) atTop (𝓝 h)

end GG
