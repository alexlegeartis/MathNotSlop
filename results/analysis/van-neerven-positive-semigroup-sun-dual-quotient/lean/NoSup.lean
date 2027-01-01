import Base
import Mathlib.Topology.ContinuousMap.Lattice
import Mathlib.Tactic.Linarith
namespace VN
open Set Filter
open scoped OnePoint Topology
theorem even_no_sup :
    ∃ S : Set (E ℝ), S.Countable ∧ S.Nonempty ∧ BddAbove S ∧ ¬ ∃ g, IsLUB S g := by
  let S := Set.range (fun n : ℕ => (spike (2*n) : E ℝ))
  have upper (k : ℕ) : (1 - spike (2*k+1) : E ℝ) ∈ upperBounds S := by
    rintro _ ⟨n,rfl⟩ x
    induction x using OnePoint.rec with
    | infty => simp
    | coe m =>
      change (spike (2*n) : E ℝ) (↑m) ≤ (1-spike (2*k+1) : E ℝ) (↑m)
      simp only [ContinuousMap.sub_apply,ContinuousMap.one_apply,spike_nat]
      split_ifs <;> norm_num <;> omega
  refine ⟨S, Set.countable_range _, Set.range_nonempty _, ⟨_,upper 0⟩, ?_⟩
  rintro ⟨g,hg⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.mp (tendsto_nat g)) (1/3) (by norm_num))
  have he := hg.1 (show (spike (2*N) : E ℝ) ∈ S from ⟨N,rfl⟩) (↑(2*N) : K)
  have ho := hg.2 (upper N) (↑(2*N+1) : K)
  change (spike (2*N) : E ℝ) (↑(2*N)) ≤ g (↑(2*N)) at he
  change g (↑(2*N+1)) ≤ (1-spike (2*N+1) : E ℝ) (↑(2*N+1)) at ho
  simp only [spike_nat, if_true, ContinuousMap.sub_apply, ContinuousMap.one_apply, sub_self] at he ho
  have ha := hN (2*N) (by omega)
  have hb := hN (2*N+1) (by omega)
  rw [Real.dist_eq,abs_lt] at ha hb
  linarith
end VN

namespace VN
open Set Filter
open scoped OnePoint Topology
/-- The actual ordered real continuous-map space has the lattice norm
property. Completeness and pointwise lattice structure are Mathlib instances. -/
theorem lattice_norm_mono {f g : E ℝ} (h : ∀ x : K, |f x| ≤ |g x|) : ‖f‖ ≤ ‖g‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  exact (by simpa only [Real.norm_eq_abs] using h x : ‖f x‖ ≤ ‖g x‖).trans (g.norm_coe_le_norm x)
open Finset in
noncomputable def evenPartial (N : ℕ) : E ℝ := ∑ n ∈ range N, spike (2*n)

lemma evenPartial_inf (N : ℕ) : evenPartial N (∞:K) = 0 := by
  induction N with
  | zero => simp [evenPartial]
  | succ N ih =>
    rw [evenPartial,Finset.sum_range_succ,ContinuousMap.add_apply]
    change evenPartial N (∞:K) + (spike (2*N) : E ℝ) (∞:K) = 0
    rw [ih,spike_inf,add_zero]

lemma evenPartial_nat (N m : ℕ) : evenPartial N (↑m) =
    (if ∃ k < N, m=2*k then 1 else 0) := by
  classical
  induction N with
  | zero => simp [evenPartial]
  | succ N ih =>
    rw [evenPartial,Finset.sum_range_succ,ContinuousMap.add_apply]
    change evenPartial N (↑m) + (spike (2*N) : E ℝ) (↑m) = _
    rw [ih,spike_nat]
    by_cases hm : m=2*N
    · have hp : ¬ ∃ k < N, m=2*k := by rintro ⟨k,hk,he⟩; omega
      have hq : ∃ k < N+1, m=2*k := ⟨N,by omega,hm⟩
      simp [hp,hq,hm]
    · have he : (∃ k < N+1, m=2*k) ↔ (∃ k < N, m=2*k) := by
        constructor
        · rintro ⟨k,hk,h⟩
          exact ⟨k,by omega,h⟩
        · rintro ⟨k,hk,h⟩
          exact ⟨k,by omega,h⟩
      simp only [if_neg hm,add_zero,he]

/-- The increasing sequence of actual finite partial sums in the earlier
paper is order-bounded but has no supremum. -/
theorem even_partial_no_sup :
    Monotone evenPartial ∧ BddAbove (Set.range evenPartial) ∧
      ¬ ∃ g, IsLUB (Set.range evenPartial) g := by
  classical
  have upper (k : ℕ) : (1-spike (2*k+1) : E ℝ) ∈ upperBounds (Set.range evenPartial) := by
    rintro _ ⟨N,rfl⟩ x
    induction x using OnePoint.rec with
    | infty =>
      change evenPartial N (∞:K) ≤ (1-spike (2*k+1) : E ℝ) (∞:K)
      simp [evenPartial_inf]
    | coe m =>
      change evenPartial N (↑m) ≤ (1-spike (2*k+1) : E ℝ) (↑m)
      rw [evenPartial_nat,ContinuousMap.sub_apply,ContinuousMap.one_apply,spike_nat]
      split_ifs with h h' h'
      · obtain ⟨j,hj,hj'⟩ := h
        omega
      · norm_num
      · norm_num
      · norm_num
  have hmono : Monotone evenPartial := by
    intro N M hNM x
    induction x using OnePoint.rec with
    | infty =>
      change evenPartial N (∞:K) ≤ evenPartial M (∞:K)
      simp [evenPartial_inf]
    | coe m =>
      change evenPartial N (↑m) ≤ evenPartial M (↑m)
      rw [evenPartial_nat,evenPartial_nat]
      by_cases h : ∃ k < N, m=2*k
      · obtain ⟨k,hk,hm⟩ := h
        simp [show ∃ j < N, m=2*j from ⟨k,hk,hm⟩,
          show ∃ j < M, m=2*j from ⟨k,lt_of_lt_of_le hk hNM,hm⟩]
      · simp only [if_neg h]
        split_ifs <;> norm_num
  refine ⟨hmono,⟨_,upper 0⟩,?_⟩
  rintro ⟨g,hg⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.mp (tendsto_nat g)) (1/3) (by norm_num))
  have he := hg.1 (show evenPartial (N+1) ∈ Set.range evenPartial from ⟨N+1,rfl⟩) (↑(2*N) : K)
  have ho := hg.2 (upper N) (↑(2*N+1) : K)
  change evenPartial (N+1) (↑(2*N)) ≤ g (↑(2*N)) at he
  change g (↑(2*N+1)) ≤ (1-spike (2*N+1) : E ℝ) (↑(2*N+1)) at ho
  rw [evenPartial_nat,if_pos (show ∃ k < N+1, 2*N=2*k from ⟨N,by omega,rfl⟩)] at he
  simp only [spike_nat, if_true, ContinuousMap.sub_apply, ContinuousMap.one_apply, sub_self] at ho
  have ha := hN (2*N) (by omega)
  have hb := hN (2*N+1) (by omega)
  rw [Real.dist_eq,abs_lt] at ha hb
  linarith

#print axioms even_partial_no_sup

#synth CompleteSpace (E ℝ)
#synth Lattice (E ℝ)
#print axioms even_no_sup
#print axioms lattice_norm_mono
end VN
