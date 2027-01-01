import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Set Filter Topology
namespace BKV
noncomputable section
/-- Slowest rate a, followed by the reciprocal rates in decreasing order.
    A zero reciprocal rate represents a collapsed waiting time. -/
abbrev Param (k : ℕ) := ℝ × (Fin k → ℝ)
def Good {k : ℕ} (p : Param k) : Prop :=
  0<p.1 ∧ Antitone p.2 ∧ ∀ i, 0≤p.2 i ∧ p.1*p.2 i≤1
def FiniteRates {k : ℕ} (p : Param k) : Prop :=
  Good p ∧ ∀ i, 0<p.2 i
def finiteDomain (k : ℕ) : Set (Param k) := {p | FiniteRates p}
def box (k : ℕ) (l u : ℝ) : Set (Param k) :=
  {p | p.1∈Icc l u ∧ Antitone p.2 ∧ ∀ i, 0≤p.2 i ∧ p.1*p.2 i≤1}
lemma box_good {k : ℕ} {l u : ℝ} (hl : 0<l) {p : Param k} (hp : p∈box k l u) :
    Good p := ⟨hl.trans_le hp.1.1,hp.2⟩
lemma box_closed (k : ℕ) (l u : ℝ) : IsClosed (box k l u) := by
  have H (i : Fin k) : IsClosed {p : Param k | 0≤p.2 i ∧ p.1*p.2 i≤1} := by
    have H₀ : Continuous (fun p : Param k => p.2 i) := (continuous_apply i).comp continuous_snd
    exact (isClosed_le continuous_const H₀).inter (isClosed_le (continuous_fst.mul H₀) (continuous_const : Continuous (fun _ : Param k => (1:ℝ))))
  have he : box k l u =
      ({p : Param k | p.1∈Icc l u} ∩ {p | Antitone p.2}) ∩ ⋂ i : Fin k,{p | 0≤p.2 i ∧ p.1*p.2 i≤1} := by
    ext p
    simp [box,and_assoc]
  rw [he]
  exact ((isClosed_Icc.preimage continuous_fst).inter (isClosed_antitone.preimage continuous_snd)).inter (isClosed_iInter H)
lemma box_compact (k : ℕ) {l u : ℝ} (hl : 0<l) : IsCompact (box k l u) := by
  have H : IsCompact (Icc l u ×ˢ Set.pi Set.univ (fun _ : Fin k => Icc (0:ℝ) (1/l))) :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  apply H.of_isClosed_subset (box_closed k l u)
  intro p hp
  refine ⟨hp.1,?_⟩
  intro i _
  refine ⟨(hp.2.2 i).1,?_⟩
  apply (le_div_iff₀ hl).2
  simpa [mul_comm] using (mul_le_mul_of_nonneg_right hp.1.1 (hp.2.2 i).1).trans (hp.2.2 i).2
lemma finite_inside {k : ℕ} (p₀ : Param k) (h₀ : FiniteRates p₀) :
    ∀ᶠ p in 𝓝 p₀, ∀ i,0<p.2 i := by
  apply eventually_all.2
  intro i
  have H : ContinuousAt (fun p : Param k => p.2 i) p₀ := ((continuous_apply i).comp continuous_snd).continuousAt
  exact H.tendsto.eventually_const_lt (h₀.2 i)
/-- Ordered actual rates; all finite on the original parameter domain. -/
def rates {k : ℕ} (p : Param k) : Fin (k+1)→ℝ := Fin.cons p.1 (fun i => (p.2 i)⁻¹)
def reciprocals {k : ℕ} (p : Param k) : Fin (k+1)→ℝ := Fin.cons p.1⁻¹ p.2
lemma reciprocals_anti {k : ℕ} {p : Param k} (hp : Good p) : Antitone (reciprocals p) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rfl
    | succ v =>
      change p.2 v≤p.1⁻¹
      rw [←one_div,le_div_iff₀ hp.1,mul_comm]
      exact (hp.2.2 v).2
  | succ u =>
    cases j using Fin.cases with
    | zero => simp at hij
    | succ v =>
      exact hp.2.1 (by simpa using hij : u≤v)
lemma rates_cont {k : ℕ} {p : Param k} (hp : FiniteRates p) : ContinuousAt rates p := by
  apply continuousAt_pi.2
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_fst.continuousAt
  · exact ((continuous_apply j).comp continuous_snd).continuousAt.inv₀ (hp.2 j).ne'
end
end BKV
