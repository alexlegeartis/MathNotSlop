import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
open scoped BigOperators
namespace Poz
noncomputable section
variable {A : Type*} [DecidableEq A]

/-- Source's single-position payoff, with stars denoted by none. -/
def delta (π:A→ℝ) (u v:Option A) : ℝ :=
  match v with
  | none => 1
  | some a => if u=some a then (π a)⁻¹ else 0

/-- Successive team bets on a prefix. Observations may themselves be marked
when computing terminal matrix entries. Overlong observations yield zero. -/
def pay (π:A→ℝ) : List (Option A) → List (Option A) → ℝ
  | [], _ => 1
  | _::_, [] => 0
  | u::w, v::T => delta π u v * pay π w T

/-- Compatibility written in terms of actual positions. -/
def Fits (w T:List (Option A)) : Prop :=
  w.length ≤ T.length ∧ ∀ i, i<w.length → ∀ a:A,
    T[i]?=some (some a) → w[i]?=some (some a)

lemma fits_nil (T:List (Option A)) : Fits [] T := by simp [Fits]
lemma fits_cons {u v:Option A} {w T:List (Option A)} :
    Fits (u::w) (v::T) ↔ (∀ a:A, v=some a → u=some a) ∧ Fits w T := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro a ha
      have H := h.2 0 (by simp) a (by simpa using ha)
      simpa using H
    · simpa using h.1
    · intro i hi a ha
      exact h.2 (i+1) (by simpa using hi) a (by simpa using ha)
  · intro h
    refine ⟨by simpa using h.2.1,?_⟩
    intro i hi a ha
    cases i with
    | zero => simpa using h.1 a (by simpa using ha)
    | succ i => exact h.2.2 i (by simpa using hi) a (by simpa using ha)

lemma delta_nonneg {π:A→ℝ} (hp:∀ a,0<π a) (u v:Option A) : 0≤delta π u v := by
  cases v with
  | none => simp [delta]
  | some a =>
    by_cases h : u=some a
    · simp [delta,h,(hp a).le]
    · simp [delta,h]
lemma delta_pos_iff {π:A→ℝ} (hp:∀ a,0<π a) (u v:Option A) :
    0<delta π u v ↔ ∀ a:A,v=some a→u=some a := by
  cases v with
  | none => simp [delta]
  | some a => simp [delta,inv_pos.mpr (hp a)]; split <;> simp_all

lemma pay_nonneg {π:A→ℝ} (hp:∀ a,0<π a) (w T:List (Option A)) : 0≤pay π w T := by
  induction w generalizing T with
  | nil => simp [pay]
  | cons u w ih => cases T with
    | nil => simp [pay]
    | cons v T => exact mul_nonneg (delta_nonneg hp u v) (ih T)

lemma pay_pos_iff {π:A→ℝ} (hp:∀ a,0<π a) (w T:List (Option A)) :
    0<pay π w T ↔ Fits w T := by
  induction w generalizing T with
  | nil => simp [pay,fits_nil]
  | cons u w ih => cases T with
    | nil => simp [pay,Fits]
    | cons v T =>
      rw [pay,fits_cons,←delta_pos_iff hp,←ih T]
      constructor
      · intro h
        have hu:=delta_nonneg hp u v
        have hv:=pay_nonneg hp w T
        constructor
        · by_contra! hbad
          have hz:=le_antisymm hbad hu
          rw [hz,zero_mul] at h
          exact (lt_irrefl _ h)
        · by_contra! hbad
          have hz:=le_antisymm hbad hv
          rw [hz,mul_zero] at h
          exact (lt_irrefl _ h)
      · exact fun h =>mul_pos h.1 h.2

lemma pay_zero_of_not_fits {π:A→ℝ} (hp:∀ a,0<π a) {w T:List (Option A)} (h:¬Fits w T) :
    pay π w T=0 := le_antisymm (le_of_not_gt (fun h' => h ((pay_pos_iff hp w T).mp h'))) (pay_nonneg hp w T)

lemma pay_zero_of_length (π:A→ℝ) {w T:List (Option A)} (h:T.length<w.length) : pay π w T=0 := by
  induction w generalizing T with
  | nil => simp at h
  | cons u w ih => cases T with
    | nil => rfl
    | cons v T => rw [pay,ih (by simpa using h),mul_zero]

/-- Recursion over all nonempty suffixes, with weight α^(1-ℓ). Longer than
team suffixes have zero payoff. This is exactly Remark 4.2 / §6. -/
def overlap (π:A→ℝ) (α:ℝ) (T:List (Option A)) : List (Option A)→ℝ
  | [] => 0
  | u::w => (α⁻¹)^w.length * pay π (u::w) T + overlap π α T w

lemma overlap_nil (π:A→ℝ) (α:ℝ) (T:List (Option A)) : overlap π α T []=0 := rfl
lemma overlap_cons (π:A→ℝ) (α:ℝ) (T:List (Option A)) (u:Option A) (w:List (Option A)) :
    overlap π α T (u::w)=(α⁻¹)^w.length * pay π (u::w) T + overlap π α T w := rfl

end
end Poz
