import Interval
import Arithmetic

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Finset BigOperators
namespace Layered

def n3 (a b : ℕ) (j : Fin 3) : ℕ := if j = 1 then b else a

def S0 : Finset (Fin 3) := {0}
def S1 : Finset (Fin 3) := {1}
def S2 : Finset (Fin 3) := {2}
def S01 : Finset (Fin 3) := {0,1}
def S12 : Finset (Fin 3) := {1,2}
def S02 : Finset (Fin 3) := {0,2}

theorem n3_pos (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : ∀ j, 0 < n3 a b j := by
  intro j; unfold n3; split <;> assumption

theorem total_n3 (a b : ℕ) : total (n3 a b) = T3 a b := by
  unfold total T3
  rw [Fin.sum_univ_three]
  simp [n3]
  omega

theorem count_n3 (a b : ℕ) : count (n3 a b) = M3 a b := by
  unfold count M3
  rw [Fin.sum_univ_three]
  simp [n3]
  have ha : 1 ≤ (2:ℕ)^a := one_le_pow₀ (by norm_num)
  have hb : 1 ≤ (2:ℕ)^b := one_le_pow₀ (by norm_num)
  omega

theorem gapCount_single (a b : ℕ) (j : Fin 3) : gapCount (n3 a b) {j} = 2^(n3 a b j) := by
  unfold gapCount
  simp
  have hh : 1 ≤ (2:ℕ)^(n3 a b j) := one_le_pow₀ (by norm_num)
  omega

theorem gapCount_pair01 (a b : ℕ) : gapCount (n3 a b) S01 = 2^a+2^b-1 := by
  unfold gapCount
  simp [S01,n3,show (0:Fin 3) ≠ 1 by decide]
  have ha : 1 ≤ (2:ℕ)^a := one_le_pow₀ (by norm_num)
  have hb : 1 ≤ (2:ℕ)^b := one_le_pow₀ (by norm_num)
  omega

theorem gapCount_pair12 (a b : ℕ) : gapCount (n3 a b) S12 = 2^a+2^b-1 := by
  unfold gapCount
  simp [S12,n3,show (1:Fin 3) ≠ 2 by decide]
  have ha : 1 ≤ (2:ℕ)^a := one_le_pow₀ (by norm_num)
  have hb : 1 ≤ (2:ℕ)^b := one_le_pow₀ (by norm_num)
  omega

theorem gapCount_empty (n : Fin s → ℕ) : gapCount n ∅ = 1 := by simp [gapCount]

/- Concrete gap partition certificates, independent of layer sizes. -/
theorem bS0 : boundaries S0 = {none,some 0} := by
  ext d
  cases d with
  | none => simp [mem_boundaries]
  | some d => fin_cases d <;> simp [mem_boundaries,S0,S1,S2,S01,S12,S02]
theorem bS1 : boundaries S1 = {none,some 1} := by
  ext d
  cases d with
  | none => simp [mem_boundaries]
  | some d => fin_cases d <;> simp [mem_boundaries,S0,S1,S2,S01,S12,S02]
theorem bS2 : boundaries S2 = {none,some 2} := by
  ext d
  cases d with
  | none => simp [mem_boundaries]
  | some d => fin_cases d <;> simp [mem_boundaries,S0,S1,S2,S01,S12,S02]
theorem bS01 : boundaries S01 = {none,some 0,some 1} := by
  ext d
  cases d with
  | none => simp [mem_boundaries]
  | some d => fin_cases d <;> simp [mem_boundaries,S0,S1,S2,S01,S12,S02]
theorem bS12 : boundaries S12 = {none,some 1,some 2} := by
  ext d
  cases d with
  | none => simp [mem_boundaries]
  | some d => fin_cases d <;> simp [mem_boundaries,S0,S1,S2,S01,S12,S02]
theorem bS02 : boundaries S02 = {none,some 0,some 2} := by
  ext d
  cases d with
  | none => simp [mem_boundaries]
  | some d => fin_cases d <;> simp [mem_boundaries,S0,S1,S2,S01,S12,S02]

theorem gS0a : gap S0 none = S12 := by
  ext i
  fin_cases i <;> simp [mem_gap,cut,S0,S1,S2,S01,S12,S02,Fin.lt_def] <;> decide
theorem gS0b : gap S0 (some 0) = ∅ := by
  ext i
  fin_cases i <;> simp [mem_gap,cut,S0,S1,S2,S01,S12,S02,Fin.lt_def] <;> decide
theorem gS1a : gap S1 none = S2 := by
  ext i
  fin_cases i <;> simp [mem_gap,cut,S0,S1,S2,S01,S12,S02,Fin.lt_def] <;> decide
theorem gS1b : gap S1 (some 1) = S0 := by
  ext i
  fin_cases i <;> simp [mem_gap,cut,S0,S1,S2,S01,S12,S02,Fin.lt_def] <;> decide
theorem gS2a : gap S2 none = ∅ := by
  ext i
  fin_cases i <;> simp [mem_gap,cut,S0,S1,S2,S01,S12,S02,Fin.lt_def] <;> decide
theorem gS2b : gap S2 (some 2) = S01 := by
  ext i
  fin_cases i <;> simp [mem_gap,cut,S0,S1,S2,S01,S12,S02,Fin.lt_def] <;> decide
theorem gS01a : gap S01 none = S2 := by
  ext i
  fin_cases i <;> simp [mem_gap,cut,S0,S1,S2,S01,S12,S02,Fin.lt_def] <;> decide
theorem gS01b : gap S01 (some 0) = ∅ := by
  ext i
  fin_cases i <;> simp [mem_gap,cut,S0,S1,S2,S01,S12,S02,Fin.lt_def] <;> decide
theorem gS01c : gap S01 (some 1) = ∅ := by
  ext i
  fin_cases i <;> simp [mem_gap,cut,S0,S1,S2,S01,S12,S02,Fin.lt_def] <;> decide
theorem gS12a : gap S12 none = ∅ := by
  ext i
  fin_cases i <;> simp [mem_gap,cut,S0,S1,S2,S01,S12,S02,Fin.lt_def] <;> decide
theorem gS12b : gap S12 (some 1) = S0 := by
  ext i
  fin_cases i <;> simp [mem_gap,cut,S0,S1,S2,S01,S12,S02,Fin.lt_def] <;> decide
theorem gS12c : gap S12 (some 2) = ∅ := by
  ext i
  fin_cases i <;> simp [mem_gap,cut,S0,S1,S2,S01,S12,S02,Fin.lt_def] <;> decide
theorem gS02a : gap S02 none = ∅ := by
  ext i
  fin_cases i <;> simp [mem_gap,cut,S0,S1,S2,S01,S12,S02,Fin.lt_def] <;> decide
theorem gS02b : gap S02 (some 0) = ∅ := by
  ext i
  fin_cases i <;> simp [mem_gap,cut,S0,S1,S2,S01,S12,S02,Fin.lt_def] <;> decide
theorem gS02c : gap S02 (some 2) = S1 := by
  ext i
  fin_cases i <;> simp [mem_gap,cut,S0,S1,S2,S01,S12,S02,Fin.lt_def] <;> decide

theorem sum_S_cases (S : Finset (Fin 3)) :
    S = ∅ ∨ S = S0 ∨ S = S1 ∨ S = S2 ∨ S = S01 ∨ S = S12 ∨ S = S02 ∨ S = univ := by
  revert S
  decide

noncomputable def U3 (a b : ℕ) (S : Finset (Fin 3)) :=
  entropy (n3 a b) (uniform (Code (n3 a b))) (whole (n3 a b) S)

theorem U3_1 (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    U3 a b S1 = Real.log (M3 a b) - 2*2^a*a*Real.log 2 / M3 a b := by
  rw [U3,entropy_whole_uniform _ (n3_pos a b ha hb),count_n3,bS1]
  simp [gS1a,gS1b,S0,S2,gapCount_single,n3,Real.log_pow]
  push_cast
  ring

theorem U3_01 (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    U3 a b S01 = Real.log (M3 a b) - 2^a*a*Real.log 2 / M3 a b := by
  rw [U3,entropy_whole_uniform _ (n3_pos a b ha hb),count_n3,bS01]
  simp [gS01a,gS01b,gS01c,S2,gapCount_single,gapCount_empty,n3,Real.log_pow,
    show (some (0:Fin 3)) ≠ some 1 by decide]
  push_cast
  ring

theorem U3_12 (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    U3 a b S12 = Real.log (M3 a b) - 2^a*a*Real.log 2 / M3 a b := by
  rw [U3,entropy_whole_uniform _ (n3_pos a b ha hb),count_n3,bS12]
  simp [gS12a,gS12b,gS12c,S0,gapCount_single,gapCount_empty,n3,Real.log_pow,
    show (some (1:Fin 3)) ≠ some 2 by decide]
  push_cast
  ring

theorem U3_02 (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    U3 a b S02 = Real.log (M3 a b) - 2^b*b*Real.log 2 / M3 a b := by
  rw [U3,entropy_whole_uniform _ (n3_pos a b ha hb),count_n3,bS02]
  simp [gS02a,gS02b,gS02c,S1,gapCount_single,gapCount_empty,n3,Real.log_pow,
    show (some (0:Fin 3)) ≠ some 2 by decide]
  push_cast
  ring

theorem U3_0_eq_2 (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    U3 a b S0 = U3 a b S2 := by
  simp [U3,entropy_whole_uniform _ (n3_pos a b ha hb),bS0,bS2,
    gS0a,gS0b,gS2a,gS2b,gapCount_pair01,gapCount_pair12,gapCount_empty]

theorem whole_union (n : Fin s → ℕ) (S R : Finset (Fin s)) :
    whole n (S ∪ R) = whole n S ∪ whole n R := by
  ext i; simp [mem_whole]
theorem whole_inter (n : Fin s → ℕ) (S R : Finset (Fin s)) :
    whole n (S ∩ R) = whole n S ∩ whole n R := by
  ext i; simp [mem_whole]
theorem whole_empty (n : Fin s → ℕ) : whole n ∅ = ∅ := by simp [whole]
theorem whole_univ (n : Fin s → ℕ) : whole n univ = univ := by simp [whole]

theorem U3_outer_subadd (a b : ℕ) (submod : ShannonSubmodular (n3 a b)) :
    U3 a b S02 ≤ U3 a b S0 + U3 a b S2 := by
  have h := submod (uniform (Code (n3 a b))) (whole (n3 a b) S0) (whole (n3 a b) S2)
  rw [← whole_union,← whole_inter,show S0 ∪ S2 = S02 by decide,
    show S0 ∩ S2 = ∅ by decide,whole_empty,entropy_empty,add_zero] at h
  exact h

theorem three_uniform_iff (a b : ℕ) (hb : 0 < b) (hab : b ≤ a)
    (submod : ShannonSubmodular (n3 a b)) :
    UniformBalanced (n3 a b) ↔ threeCondition a b := by
  classical
  have ha : 0 < a := by omega
  let k := kappa (n3 a b)
  have hM : (0:ℝ) < M3 a b := by exact_mod_cast M3_pos a b
  have hT : (0:ℝ) < T3 a b := by unfold T3; positivity
  have hk : k * T3 a b = Real.log (M3 a b) := by
    dsimp [k,kappa]
    rw [total_n3,count_n3]
    field_simp
  have hcrit : threeCondition a b ↔ (2^a*Real.log 2 : ℝ) ≤ k*M3 a b := by
    unfold threeCondition
    rw [← hk]
    have e1 : (M3 a b : ℝ) * (k*T3 a b) = (k*M3 a b)*T3 a b := by ring
    have e2 : (2:ℝ)^a*T3 a b*Real.log 2 = ((2:ℝ)^a*Real.log 2)*T3 a b := by ring
    rw [e1,e2]
    exact mul_le_mul_iff_left₀ hT
  have hmid : k*b ≤ U3 a b S1 ↔ threeCondition a b := by
    rw [U3_1 a b ha hb,← hk,hcrit,← div_le_iff₀ hM]
    have haR : (0:ℝ) < a := by exact_mod_cast ha
    have e : k * (T3 a b : ℝ) - 2*2^a*a*Real.log 2 / M3 a b - k*b =
        2*a*(k - 2^a*Real.log 2 / M3 a b) := by unfold T3; push_cast; ring
    constructor
    · intro h
      have hh : 0 ≤ 2*(a:ℝ)*(k-2^a*Real.log 2/M3 a b) := by rw [← e]; linarith
      have h' := (mul_nonneg_iff_of_pos_left (show 0 < 2*(a:ℝ) by positivity)).mp hh
      linarith
    · intro h
      have hh := mul_nonneg (show 0 ≤ 2*(a:ℝ) by positivity) (sub_nonneg.mpr h)
      rw [← e] at hh
      linarith
  constructor
  · intro h
    apply hmid.mp
    have h' := h (whole (n3 a b) S1)
    rw [card_whole,total_n3,count_n3,← hk] at h'
    rw [show (∑ j ∈ S1,n3 a b j) = b by simp [S1,n3]] at h'
    change k*b ≤ entropy (n3 a b) (uniform _) (whole (n3 a b) S1)
    by_contra hn
    have hh := mul_lt_mul_of_pos_left (lt_of_not_ge hn) hT
    linarith
  · intro h Q
    have hmid' := hmid.mpr h
    have hC : (2^a*Real.log 2 : ℝ) ≤ k*M3 a b := hcrit.mp h
    have hD : (2^b*Real.log 2 : ℝ) ≤ k*M3 a b := by
      apply le_trans _ hC
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
      exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < (2:ℕ)) hab
    have hca := (div_le_iff₀ hM).mpr hC
    have hdb := (div_le_iff₀ hM).mpr hD
    have h01 : k*(a+b:ℕ) ≤ U3 a b S01 := by
      rw [U3_01 a b ha hb,← hk]
      unfold T3
      push_cast
      rw [show (2:ℝ)^a*a*Real.log 2/M3 a b = a*(2^a*Real.log 2/M3 a b) by ring]
      linarith [mul_le_mul_of_nonneg_left hca (Nat.cast_nonneg a)]
    have h12 : k*(a+b:ℕ) ≤ U3 a b S12 := by
      rw [U3_12 a b ha hb,← hk]
      unfold T3
      push_cast
      rw [show (2:ℝ)^a*a*Real.log 2/M3 a b = a*(2^a*Real.log 2/M3 a b) by ring]
      linarith [mul_le_mul_of_nonneg_left hca (Nat.cast_nonneg a)]
    have h02 : k*(2*a:ℕ) ≤ U3 a b S02 := by
      rw [U3_02 a b ha hb,← hk]
      unfold T3
      push_cast
      rw [show (2:ℝ)^b*b*Real.log 2/M3 a b = b*(2^b*Real.log 2/M3 a b) by ring]
      linarith [mul_le_mul_of_nonneg_left hdb (Nat.cast_nonneg b)]
    have hsub := U3_outer_subadd a b submod
    have he := U3_0_eq_2 a b ha hb
    have h0 : k*a ≤ U3 a b S0 := by push_cast at h02; linarith
    have h2 : k*a ≤ U3 a b S2 := by linarith
    have hW (S : Finset (Fin 3)) : k*(whole (n3 a b) S).card ≤ U3 a b S := by
      rcases sum_S_cases S with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · simp [whole_empty,U3,entropy_empty]
      · simpa [card_whole,S0,n3] using h0
      · simpa [card_whole,S1,n3] using hmid'
      · simpa [card_whole,S2,n3] using h2
      · simpa [card_whole,S01,n3,show (0:Fin 3) ≠ 1 by decide] using h01
      · simpa [card_whole,S12,n3,show (1:Fin 3) ≠ 2 by decide,Nat.add_comm] using h12
      · simpa [card_whole,S02,n3,show (0:Fin 3) ≠ 2 by decide,two_mul] using h02
      · rw [whole_univ,U3,whole_univ,entropy_uniform,card_univ,card_coord,total_n3,count_n3]
        simp [fiber_full, hk]
    obtain ⟨S,hs⟩ := corner_minimum (n3 a b) _ (uniform_invariant _) submod k
    have hsq := hs Q
    have hw := hW S
    dsimp [objective,U3] at hsq hw
    have hQ : k*Q.card ≤ entropy (n3 a b) (uniform _) Q := by linarith
    rw [count_n3,total_n3,← hk]
    have hmul := mul_le_mul_of_nonneg_right hQ hT.le
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hmul

theorem original_three_counterexample (submod : ShannonSubmodular (n3 6 3)) :
    ¬ UniformBalanced (n3 6 3) := by
  rw [three_uniform_iff 6 3 (by decide) (by decide) submod,three_classification 6 3 (by decide) (by decide)]
  norm_num [allowed]

end Layered

