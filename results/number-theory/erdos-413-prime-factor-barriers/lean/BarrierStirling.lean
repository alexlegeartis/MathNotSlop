import BarrierVacancyMass
open scoped BigOperators
namespace OSP.Erdos413

noncomputable def logFactorialError (n : ℕ) :=
  Real.log (n.factorial:ℝ)-((n:ℝ)*Real.log (n:ℝ)-(n:ℝ))

theorem logFactorialError_bounds {n : ℕ} (h : 0<n) :
    1 ≤ logFactorialError n ∧ logFactorialError n ≤ 1+Real.log (n:ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : n=0
    · subst n
      simp [logFactorialError]
    have hn0 : 0<n := Nat.pos_of_ne_zero hn
    obtain ⟨hl,hu⟩ := ih hn0
    have Hn : (0:ℝ)<n := Nat.cast_pos.mpr hn0
    have Hs : (0:ℝ)<(n:ℝ)+1 := by positivity
    have Hf : (0:ℝ)<n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
    let L := Real.log (((n:ℝ)+1)/n)
    have hL : L = Real.log ((n:ℝ)+1)-Real.log (n:ℝ) :=
      Real.log_div Hs.ne' Hn.ne'
    have hD : logFactorialError (n+1)=logFactorialError n+(1-(n:ℝ)*L) := by
      unfold logFactorialError
      rw [Nat.factorial_succ]
      push_cast
      rw [Real.log_mul Hs.ne' Hf.ne',hL]
      ring
    have hA := Real.log_le_sub_one_of_pos (div_pos Hs Hn)
    change L ≤ ((n:ℝ)+1)/n-1 at hA
    have ha := mul_le_mul_of_nonneg_left hA Hn.le
    have ha' : (n:ℝ)*L ≤ 1 := by
      have HH : (n:ℝ)*(((n:ℝ)+1)/n-1)=1 := by field_simp [Hn.ne'] <;> ring
      exact ha.trans_eq HH
    have hB := Real.log_le_sub_one_of_pos (div_pos Hn Hs)
    rw [Real.log_div Hn.ne' Hs.ne',← neg_sub,← hL] at hB
    have hb := mul_le_mul_of_nonneg_left hB Hs.le
    have hb' : (1:ℝ) ≤ ((n:ℝ)+1)*L := by
      have hh : ((n:ℝ)+1)*((n:ℝ)/((n:ℝ)+1)-1) = -1 := by field_simp; ring
      rw [hh] at hb
      nlinarith
    rw [hD]
    push_cast
    constructor
    · linarith
    · rw [← sub_add_cancel (Real.log ((n:ℝ)+1)) (Real.log (n:ℝ)),← hL]
      nlinarith

theorem logFactorialError_sum {J : Type*} (P : Finset J) (n : J → ℕ) (B : ℕ)
    (hB : 0<B) (h : ∀ i∈P, n i≤B) :
    0 ≤ ∑ i∈P,logFactorialError (n i) ∧
    (∑ i∈P,logFactorialError (n i)) ≤ (P.card:ℝ)*(1+Real.log (B:ℝ)) := by
  have H i (hi:i∈P) : 0 ≤ logFactorialError (n i) ∧
      logFactorialError (n i) ≤ 1+Real.log (B:ℝ) := by
    by_cases hz : n i=0
    · simp [hz,logFactorialError]
      have hB' : (1:ℝ)≤B := by exact_mod_cast hB
      linarith [Real.log_nonneg hB']
    have hp : 0<n i := Nat.pos_of_ne_zero hz
    obtain ⟨hl,hu⟩ := logFactorialError_bounds hp
    exact ⟨by linarith,hu.trans (add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr hp)
      (Nat.cast_le.mpr (h i hi))) 1)⟩
  refine ⟨Finset.sum_nonneg (fun i hi => (H i hi).1),?_⟩
  calc
    _ ≤ ∑ _i ∈ P, (1+Real.log (B:ℝ)) := Finset.sum_le_sum (fun i hi => (H i hi).2)
    _ = _ := by simp; ring

#print axioms logFactorialError_sum
end OSP.Erdos413
