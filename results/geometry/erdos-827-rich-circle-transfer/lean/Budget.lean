import OneScore
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OSP.Erdos827
noncomputable section

theorem bad_exponents {t : ℝ} (ht : 1≤t) :
    ∀ a b : ℕ, 200*(a:ℤ)-158*(b:ℤ) ≤ 40 →
      (t^200)^a * ((t⁻¹)^158)^b ≤ t^40 := by
  intro a b h
  have ht0 : 0<t := by linarith
  have he : (t^200)^a * ((t⁻¹)^158)^b = t^(200*(a:ℤ)-158*(b:ℤ)) := by
    rw [← pow_mul,← pow_mul,inv_pow,← zpow_natCast,← zpow_natCast,
      ← zpow_neg,← zpow_add₀ ht0.ne']
    push_cast
    rfl
  rw [he,← zpow_natCast]
  exact zpow_le_zpow_right₀ ht h

theorem all_bad_exponents {t : ℝ} (ht : 1≤t) :
    ∀ a b : ℕ, (a,b) ∈
      ([(3,4),(4,5),(8,10),(7,9),(6,8),(5,7),(12,15),(16,20)] : List (ℕ×ℕ)) →
      (t^200)^a*((t⁻¹)^158)^b≤t^40 := by
  intro a b h
  apply bad_exponents ht
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> norm_num

theorem stock_score_budget {t G C B H : ℝ} (ht : 1≤t) (hG : 0<G)
    (hC : 0≤C) (hTC : 4*C≤t^2) (hB : B≤C*t^40)
    (hH : H≤t^52/G) :
    t^42/2≤(t^200)*((t⁻¹)^158)-B-(G/(4*t^10))*H := by
  have ht0 : 0<t := by linarith
  have hd : 0<4*t^10 := by positivity
  have hmul : (t^200)*((t⁻¹)^158)=t^42 := by
    rw [inv_pow, ← div_eq_mul_inv,div_eq_iff (pow_ne_zero _ ht0.ne')]
    rw [←pow_add]
  have hB' : B≤t^42/4 := by
    have h := mul_le_mul_of_nonneg_right hTC (show 0≤t^40 by positivity)
    have ht' : t^2*t^40=t^42 := (pow_add _ _ _).symm
    nlinarith only [hB,h,ht']
  have hmult := mul_le_mul_of_nonneg_left hH
    (div_nonneg hG.le (le_of_lt hd))
  have hh : G/(4*t^10)*(t^52/G)=t^42/4 := by
    rw [div_mul_div_comm,mul_comm G,mul_div_mul_right _ _ hG.ne']
    apply (div_eq_iff hd.ne').2
    calc
      _ = t^42*t^10 := pow_add t 42 10
      _ = _ := by ring
  rw [hmul]
  rw [hh] at hmult
  linarith only [hB',hmult]

#print axioms all_bad_exponents
#print axioms stock_score_budget
end
end OSP.Erdos827
