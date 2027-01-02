import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
namespace CSS
variable (r : ℕ → ℝ) (d : ℕ → Bool) (hr : ∀ n, 0 ≤ r n ∧ r n < 1)
    (hs : ∀ n, r (n+1) = 2*r n - (if d n then 1 else 0))
include hr hs
theorem alt_fraction {t : ℕ} (ha : ∀ n≥t, d (n+1) ≠ d n) :
    r t = if d t then 2/3 else 1/3 := by
  let E := fun n => r n - (if d n then (2:ℝ)/3 else 1/3)
  have step (n : ℕ) (h : t ≤ n) : E (n+1) = 2 * E n := by
    have a := ha n h
    unfold E
    rw [hs]
    cases e : d n <;> cases f : d (n+1) <;> simp [e,f] at a ⊢ <;> ring
  have iter (k : ℕ) : E (t+k) = (2:ℝ)^k * E t := by
    induction k with
    | zero => simp
    | succ k ih => rw [← Nat.add_assoc,step _ (by omega),ih,pow_succ]; ring
  suffices E t = 0 from sub_eq_zero.mp this
  by_contra h
  have hp := abs_pos.mpr h
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/|E t|) (by norm_num : (1:ℝ)<2)
  have e := (div_lt_iff₀ hp).mp hk
  rw [← abs_of_pos (show (0:ℝ)<2^k by positivity),← abs_mul,← iter] at e
  have bound : |E (t+k)| ≤ 1 := by
    unfold E
    rw [abs_le]
    have := hr (t+k)
    split <;> constructor <;> linarith
  exact (not_lt_of_ge bound) e
theorem alt_from_fraction {t : ℕ} (ha : r t = 1/3 ∨ r t = 2/3) :
    ∀ n≥t, d (n+1) ≠ d n := by
  have f (i : ℕ) (h : r i = 1/3 ∨ r i = 2/3) :
      (d i = false ∧ r i = 1/3 ∧ r (i+1) = 2/3) ∨
      (d i = true ∧ r i = 2/3 ∧ r (i+1) = 1/3) := by
    have hi := hr (i+1)
    have he := hs i
    cases e : d i <;> simp [e] at he ⊢ <;> rcases h with a|a <;> constructor <;> linarith
  have inv (n : ℕ) (h : t ≤ n) : r n = 1/3 ∨ r n = 2/3 := by
    induction n,h using Nat.le_induction with
    | base => exact ha
    | succ n h ih =>
      rcases f n ih with ⟨_,_,a⟩|⟨_,_,a⟩
      · exact Or.inr a
      · exact Or.inl a
  intro n hn
  rcases f n (inv n hn) with ⟨e,_,a⟩|⟨e,_,a⟩ <;>
    rcases f (n+1) (inv _ (by omega)) with ⟨g,b,_⟩|⟨g,b,_⟩ <;>
    simp [e,g] <;> linarith
end CSS
