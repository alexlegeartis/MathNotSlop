import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose
namespace CW
theorem meshExists {a b r : ℝ} (hr : 0 < r) (hab : a+5*r/2 ≤ b)
    (P : ℕ → ℝ → ℝ → Prop)
    (step : ∀ i x, a ≤ x → x+5*r/2 ≤ b →
      ∃ y, x+3*r/2 ≤ y ∧ y ≤ x+5*r/2 ∧ P i x y) :
    ∃ (t : ℕ → ℝ) (N : ℕ), 0 < N ∧ t 0 = a ∧ b < t N + 5*r/2 ∧
      (∀ i, a ≤ t i ∧ t i ≤ b) ∧
      ∀ i < N, t i + 3*r/2 ≤ t (i+1) ∧ t (i+1) ≤ t i+5*r/2 ∧ P i (t i) (t (i+1)) := by
  classical
  have total : ∀ (i : ℕ) (x : ℝ), ∃ y : ℝ,
      (a ≤ x → x ≤ b → a ≤ y ∧ y ≤ b) ∧
      (a ≤ x → x+5*r/2 ≤ b → x+3*r/2 ≤ y ∧ y ≤ x+5*r/2 ∧ P i x y) := by
    intro i x
    by_cases ok : a ≤ x ∧ x+5*r/2 ≤ b
    · obtain ⟨y,l,u,p⟩ := step i x ok.1 ok.2
      exact ⟨y, fun _ _ => ⟨by linarith [ok.1],by linarith [ok.2]⟩,fun _ _ => ⟨l,u,p⟩⟩
    · exact ⟨x,fun ha hb => ⟨ha,hb⟩,fun ha hb => False.elim (ok ⟨ha,hb⟩)⟩
  choose F bounds advance using total
  let t : ℕ → ℝ := Nat.rec a F
  have allT : ∀ i, a ≤ t i ∧ t i ≤ b := by
    intro i
    induction i with
    | zero => change a ≤ a ∧ a ≤ b; constructor <;> linarith
    | succ i ih => exact bounds i (t i) ih.1 ih.2
  have hf (i : ℕ) (h : t i+5*r/2 ≤ b) :
      t i+3*r/2 ≤ t (i+1) ∧ t (i+1) ≤ t i+5*r/2 ∧ P i (t i) (t (i+1)) :=
    advance i (t i) (allT i).1 h
  have stop : ∃ i, b < t i+5*r/2 := by
    by_contra! h
    obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/r)
    have lb : ∀ i : ℕ, a+i*r ≤ t i := by
      intro i
      induction i with
      | zero => simp [t]
      | succ i ih =>
        rw [Nat.cast_succ]
        linarith [(hf i (h i)).1]
    linarith [(div_lt_iff₀ hr).mp hn,lb n,(allT n).2]
  refine ⟨t,Nat.find stop,?_,rfl,Nat.find_spec stop,allT,?_⟩
  · exact Nat.pos_of_ne_zero (fun e => by
      have hh := Nat.find_spec stop
      rw [e] at hh
      exact (not_lt_of_ge hab) hh)
  · intro i hi
    have h := le_of_not_gt (Nat.find_min stop hi)
    exact hf i h

theorem meshPair {t : ℕ → ℝ} {N : ℕ} {x r : ℝ} (hr : 0 < r) (hn : 0 < N)
    (hx : t 0 ≤ x) (hy : x ≤ t N + 5*r/2)
    (step : ∀ i < N, t i ≤ t (i+1) ∧ t (i+1) ≤ t i+5*r/2) :
    ∃ i < N, |x-t i| ≤ 5*r ∧ |x-t (i+1)| ≤ 5*r := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases h : t n ≤ x
    · refine ⟨n,Nat.lt_succ_self _,?_⟩
      obtain ⟨l,u⟩ := step n (Nat.lt_succ_self _)
      constructor <;> rw [abs_le] <;> constructor <;> linarith
    · have hp : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact h hx)
      obtain ⟨i,hi,hp'⟩ := ih hp (by linarith) (fun j hj => step j (Nat.lt_succ_of_lt hj))
      exact ⟨i,Nat.lt_succ_of_lt hi,hp'⟩
end CW
