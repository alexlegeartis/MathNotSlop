import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Set Filter
open scoped OnePoint Topology
namespace VN
noncomputable section

abbrev K := OnePoint ℕ
abbrev E (𝕜 : Type*) [RCLike 𝕜] := C(K,𝕜)
abbrev Dual (𝕜 : Type*) [RCLike 𝕜] := StrongDual 𝕜 (E 𝕜)

variable {𝕜 : Type*} [RCLike 𝕜]

lemma tendsto_nat (f : E 𝕜) : Tendsto (fun n : ℕ => f (↑n)) atTop (𝓝 (f ∞)) :=
  (OnePoint.continuous_iff_from_nat f).mp f.continuous

lemma eq_nat {f g : E 𝕜} (h : ∀ n : ℕ, f (↑n) = g (↑n)) : f = g := by
  ext x
  induction x using OnePoint.rec with
  | infty =>
    exact tendsto_nhds_unique (tendsto_nat f) ((tendsto_nat g).congr (fun n => (h n).symm))
  | coe n => exact h n

/-- An arbitrary finite prefixMap followed by a constant limit. -/
def prefixMap (u : ℕ → 𝕜) (a : 𝕜) (N : ℕ) : E 𝕜 :=
  OnePoint.continuousMapMkNat (fun n => if n < N then u n else a) a
    (by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      simp [not_lt.mpr hn])

@[simp] lemma prefix_nat (u : ℕ → 𝕜) (a : 𝕜) (N n : ℕ) :
    prefixMap u a N (↑n) = if n < N then u n else a := rfl
@[simp] lemma prefix_inf (u : ℕ → 𝕜) (a : 𝕜) (N : ℕ) : prefixMap u a N ∞ = a := rfl

def tail (N : ℕ) : E 𝕜 := prefixMap (fun _ => 0) 1 N
@[simp] lemma tail_nat (N n : ℕ) : (tail N : E 𝕜) (↑n) = if n < N then 0 else 1 := rfl
@[simp] lemma tail_inf (N : ℕ) : (tail N : E 𝕜) ∞ = 1 := rfl
lemma tail_zero : (tail 0 : E 𝕜) = 1 := by apply eq_nat; simp
lemma tail_norm (N : ℕ) : ‖(tail N : E 𝕜)‖ = 1 := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro x
    induction x using OnePoint.rec with
    | infty => simp
    | coe n => by_cases h : n < N <;> simp [h]
  · simpa only [tail_inf,norm_one] using (tail N : E 𝕜).norm_coe_le_norm ∞

def spike (n : ℕ) : E 𝕜 := tail n - tail (n+1)
@[simp] lemma spike_nat (n k : ℕ) : (spike n : E 𝕜) (↑k) = if k=n then 1 else 0 := by
  unfold spike
  change (tail n : E 𝕜) (↑k) - tail (n+1) (↑k) = _
  rw [tail_nat,tail_nat]
  rcases lt_trichotomy k n with h | rfl | h
  · simp [h,h.trans (Nat.lt_succ_self _),ne_of_lt h]
  · simp
  · simp [not_lt.mpr h.le,not_lt.mpr (Nat.succ_le_of_lt h),ne_of_gt h]
@[simp] lemma spike_inf (n : ℕ) : (spike n : E 𝕜) ∞ = 0 := by simp [spike]

/-- The actual point-evaluation functionals. -/
def point (x : K) : Dual 𝕜 := ContinuousMap.evalCLM 𝕜 x
@[simp] lemma point_apply (x : K) (f : E 𝕜) : point x f = f x := rfl
lemma point_norm (x : K) : ‖(point x : Dual 𝕜)‖ = 1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    simpa using f.norm_coe_le_norm x
  · have h := (point x : Dual 𝕜).le_opNorm (1 : E 𝕜)
    simpa using h

/-- Approximation by the first N coordinates and then the limit value. -/
def cut (N : ℕ) (f : E 𝕜) : E 𝕜 := prefixMap (fun n => f (↑n)) (f ∞) N
lemma cut_tendsto (f : E 𝕜) : Tendsto (fun N => cut N f) atTop (𝓝 f) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (tendsto_nat f) (ε/2) (by linarith)
  refine ⟨N,fun n hn => ?_⟩
  rw [dist_eq_norm]
  have h : ‖cut n f-f‖ ≤ ε/2 := by
    apply (ContinuousMap.norm_le _ (by linarith)).mpr
    intro x
    induction x using OnePoint.rec with
    | infty => simp [cut,hε.le,show 0 ≤ ε/2 by linarith]
    | coe k =>
      change ‖cut n f (↑k)-f (↑k)‖ ≤ ε/2
      by_cases hk : k < n
      · simp [cut,hk,show 0 ≤ ε/2 by linarith]
      · rw [cut,prefix_nat,if_neg hk,norm_sub_rev]
        have hh := hN k (hn.trans (Nat.le_of_not_gt hk))
        rw [dist_eq_norm] at hh
        exact hh.le
  linarith
lemma cut_eq_sum (N : ℕ) (f : E 𝕜) :
    cut N f = (∑ n ∈ Finset.range N, f (↑n) • spike n) + f ∞ • tail N := by
  apply eq_nat
  intro k
  change cut N f (↑k) = _
  simp only [cut,prefix_nat,ContinuousMap.add_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply,spike_nat,tail_nat,smul_eq_mul]
  by_cases hk : k < N
  · rw [if_pos hk,if_pos hk,mul_zero,add_zero,Finset.sum_eq_single k]
    · simp
    · intro b hb hne; simp [hne.symm]
    · intro h; exact (h (Finset.mem_range.mpr hk)).elim
  · rw [if_neg hk,if_neg hk,mul_one]
    rw [Finset.sum_eq_zero]
    · simp
    · intro b hb
      have hne : k ≠ b := by intro h; subst b; exact hk (Finset.mem_range.mp hb)
      simp [hne]

#print axioms cut_tendsto
#print axioms cut_eq_sum
end
end VN
