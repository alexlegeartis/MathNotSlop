import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open Finset
open scoped BigOperators Classical
namespace Footrule
noncomputable section

lemma geom_identity (r:ℝ) (N:ℕ) : (1-r)*(∑ k∈range N,r^k)=1-r^N := by
  induction N with
  | zero=>simp
  | succ N ih=>
    rw [sum_range_succ,pow_succ,mul_add,ih]
    ring
lemma geom_bound {r:ℝ} (hr:0≤r) (h1:r<1) (N:ℕ):∑ k∈range N,r^k ≤ 1/(1-r) := by
  have H:=geom_identity r N
  apply (le_div_iff₀ (sub_pos.mpr h1)).mpr
  rw [mul_comm]
  linarith only [H,pow_nonneg hr N]

lemma injective_geom {α:Type*} (s:Finset α) (e:α→ℕ) {r:ℝ} (hr:0≤r) (h1:r<1)
    (hinj:Set.InjOn e ↑s) {N:ℕ} (hN:∀ a∈s,e a<N):
    ∑ a∈s,r^(e a) ≤ 1/(1-r) := by
  classical
  have H:s.image e⊆range N:=by
    intro k hk
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hk
    exact mem_range.mpr (hN a ha)
  calc
    _ = ∑ k∈s.image e,r^k:=by rw [sum_image hinj]
    _ ≤ ∑ k∈range N,r^k := sum_le_sum_of_subset_of_nonneg H (fun k _ _=>pow_nonneg hr k)
    _ ≤ _ := geom_bound hr h1 N
lemma injective_geom_shift {α:Type*} (s:Finset α) (e:α→ℕ) {r:ℝ} (hr:0≤r) (h1:r<1)
    (hinj:Set.InjOn e ↑s) {N:ℕ} (hN:∀ a∈s,e a<N):
    ∑ a∈s,r^(e a+1) ≤ r/(1-r) := by
  have H:=injective_geom s e hr h1 hinj hN
  simp_rw [pow_succ]
  rw [←sum_mul]
  calc
    _ ≤ (1/(1-r))*r := mul_le_mul_of_nonneg_right H hr
    _ = _ := by ring

#print axioms geom_bound
#print axioms injective_geom_shift
end
end Footrule
