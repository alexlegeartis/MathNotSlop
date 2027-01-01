import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped BigOperators Topology
open Filter Finset

namespace LS

theorem bounded_multipliable {ι : Type*} (f : ι → ℝ)
    (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) : Multipliable f := by
  classical
  let P : Finset ι → ℝ := fun s => ∏ i ∈ s, f i
  have ha : Antitone P := by
    intro s t hst
    exact Finset.prod_le_prod_of_subset_of_le_one hst
      (fun i _ => h0 i) (fun i _ _ => h1 i)
  have hb : BddBelow (Set.range P) := by
    refine ⟨0, ?_⟩
    rintro x ⟨s, rfl⟩
    exact Finset.prod_nonneg (fun i _ => h0 i)
  exact ⟨iInf P, tendsto_atTop_ciInf ha hb⟩

theorem prod_tendsto {f : ℕ → ℝ} (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) :
    Tendsto (fun n => ∏ i ∈ range n, f i) atTop (𝓝 (∏' i, f i)) :=
  (bounded_multipliable f h0 h1).tendsto_prod_tprod_nat

theorem tprod_nonneg_le_one {ι : Type*} {f : ι → ℝ}
    (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) :
    0 ≤ ∏' i, f i ∧ (∏' i, f i) ≤ 1 := by
  have hf := (bounded_multipliable f h0 h1).hasProd
  exact ⟨ge_of_tendsto' hf (fun s => Finset.prod_nonneg (fun i _ => h0 i)),
    le_of_tendsto' hf (fun s => Finset.prod_le_one (fun i _ => h0 i) (fun i _ => h1 i))⟩

theorem tprod_mono_bounded {ι : Type*} {f g : ι → ℝ}
    (h0 : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) (h1 : ∀ i, g i ≤ 1) :
    (∏' i, f i) ≤ ∏' i, g i := by
  have hf := (bounded_multipliable f h0 (fun i => (hfg i).trans (h1 i))).hasProd
  have hg := (bounded_multipliable g (fun i => (h0 i).trans (hfg i)) h1).hasProd
  exact le_of_tendsto_of_tendsto' hf hg
    (fun s => Finset.prod_le_prod (fun i _ => h0 i) (fun i _ => hfg i))

theorem tprod_le_finite {ι : Type*} [DecidableEq ι] {f : ι → ℝ} (s : Finset ι)
    (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) :
    (∏' i, f i) ≤ ∏ i ∈ s, f i := by
  have hf := (bounded_multipliable f h0 h1).hasProd
  refine le_of_tendsto hf ?_
  filter_upwards [eventually_ge_atTop s] with t hst
  exact Finset.prod_le_prod_of_subset_of_le_one hst
    (fun i _ => h0 i) (fun i _ _ => h1 i)

-- A finite union bound for product deficits.
theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ u i) (h1 : ∀ i ∈ s, u i ≤ 1) :
    1 - ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1-u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h0a := h0 a (Finset.mem_insert_self _ _)
    have h1a := h1 a (Finset.mem_insert_self _ _)
    have hs0 : ∀ i ∈ s, 0 ≤ u i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, u i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hm := mul_le_mul_of_nonneg_left (ih hs0 hs1) (sub_nonneg.mpr h1a)
    have hsum : 0 ≤ ∑ i ∈ s, u i := Finset.sum_nonneg hs0
    nlinarith [mul_nonneg h0a hsum]

theorem one_sub_sum_bound_le_tprod {ι : Type*} (u : ι → ℝ) (B : ℝ)
    (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1)
    (hs : ∀ s : Finset ι, ∑ i ∈ s, u i ≤ B) :
    1-B ≤ ∏' i, (1-u i) := by
  have hf := (bounded_multipliable (fun i => 1-u i)
    (fun i => sub_nonneg.mpr (h1 i)) (fun i => by linarith [h0 i])).hasProd
  apply ge_of_tendsto' hf
  intro s
  exact le_trans (by linarith [hs s])
    (one_sub_sum_le_prod s u (fun i _ => h0 i) (fun i _ => h1 i))

end LS
