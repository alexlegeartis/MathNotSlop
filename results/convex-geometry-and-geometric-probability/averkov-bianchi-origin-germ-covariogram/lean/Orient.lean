import Mathlib.Data.Real.Basic
import Mathlib.Tactic
open Finset
theorem traceOrient {ι : Type*} [Fintype ι] (s : ι → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (c w : ι → ι → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hc : ∀ i j, 0 < w i j → 0 < c i j)
    (ht : (∑ i, ∑ j, (1 - s i * s j) * c i j * w i j) = 0)
    (i j : ι) (hij : Relation.ReflTransGen (fun u v => 0 < w u v) i j) :
    s i = s j := by
  let f := fun u v => (1 - s u * s v) * c u v * w u v
  have hn (u v) : 0 ≤ f u v := by
    rcases (hw u v).eq_or_lt with h|h
    · simp [f,← h]
    have h1 : 0 ≤ 1 - s u * s v := by
      rcases hs u with a|a <;> rcases hs v with b|b <;> rw [a,b] <;> norm_num
    exact mul_nonneg (mul_nonneg h1 (hc u v h).le) h.le
  have edge (u v) (h : 0 < w u v) : s u = s v := by
    have hu : f u v ≤ ∑ t, f u t :=
      single_le_sum (f:=f u) (fun t _ => hn u t) (mem_univ v)
    have hv : (∑ t, f u t) ≤ ∑ r, ∑ t, f r t :=
      single_le_sum (f:=fun r => ∑ t, f r t)
        (fun r _ => sum_nonneg fun t _ => hn r t) (mem_univ u)
    have hz : f u v ≤ 0 := (hu.trans hv).trans_eq ht
    have hp := hc u v h
    unfold f at hz
    rcases hs u with a|a <;> rcases hs v with b|b <;> rw [a,b] at hz ⊢ <;> norm_num at hz ⊢ <;> nlinarith [mul_pos hp h]
  induction hij with
  | refl => rfl
  | tail _ h ih => exact ih.trans (edge _ _ h)
