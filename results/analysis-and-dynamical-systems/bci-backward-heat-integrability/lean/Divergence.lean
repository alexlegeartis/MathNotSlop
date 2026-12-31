import LowerNorm
open scoped ENNReal NNReal Topology BigOperators
open MeasureTheory Filter Set
namespace BCI
noncomputable section
theorem bad_exponent {β b p t : ℝ} (hb : 0 ≤ b) (hp : 0 < p)
    (hbad : p*t<β ∨ (p*t=β ∧ b=1)) (j : ℕ)
    (hsize : 2/(β/p-t) ≤ N j) (hsize' : 2*p ≤ N j) :
    N j ≤ (β/p-t)*w j^2+(b/p)*w j-N j := by
  rcases hbad with h | ⟨h,hb1⟩
  · have hδ : 0 < β/p-t := by
      have hh := (lt_div_iff₀ hp).2 (by simpa [mul_comm] using h)
      linarith
    have hmul := (div_le_iff₀ hδ).1 hsize
    have hsq : N j^2 ≤ w j^2 := sq_le_sq' (by linarith [N_pos j,w_pos j]) (w_ge_N j)
    have hmul' := mul_le_mul_of_nonneg_right hmul (N_pos j).le
    have hmul'' := mul_le_mul_of_nonneg_left hsq hδ.le
    have hb' : 0 ≤ (b/p)*w j := by positivity [w_pos j]
    nlinarith only [hmul',hmul'',hb']
  · have heq : β/p = t := (div_eq_iff hp.ne').2 (by linarith [mul_comm p t])
    rw [hb1,heq,sub_self,zero_mul,zero_add]
    have hmul := mul_le_mul_of_nonneg_right hsize' (N_pos j).le
    have hh : 2*N j ≤ w j/p := by
      apply (le_div_iff₀ hp).2
      unfold w
      nlinarith only [hmul]
    rw [one_div_mul_eq_div]
    linarith only [hh]
theorem U_not_integrable {β b p t : ℝ}
    (hβ : 0 < β) (hb : 0 ≤ b) (hp : 1 ≤ p) (ht : 0 < t)
    (hbad : p*t<β ∨ (p*t=β ∧ b=1)) :
    ¬ LP p (U β b t) := by
  intro h
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have htβ : t ≤ β := by
    have hh : t ≤ p*t := le_mul_of_one_le_left ht.le hp
    rcases hbad with hh' | ⟨hh',_⟩ <;> linarith
  let Z := eLpNorm (U β b t) (ENNReal.ofReal p) volume
  let C := lowerC β p
  have hC : 0 < C := lowerC_pos hβ hp0
  have hZ : Z ≠ ∞ := h.2.ne
  let L : ℝ := max (max (2*(1+4*β)) (2/(β/p-t))) (max (2*p) ((Z.toReal+1)/C))
  obtain ⟨j,hj⟩ := exists_nat_ge L
  have hjN : L ≤ N j := hj.trans (by unfold N; linarith)
  have hj1 : 2*(1+4*β) ≤ N j := (le_max_left _ _).trans ((le_max_left _ _).trans hjN)
  have hj2 : 2/(β/p-t) ≤ N j := (le_max_right _ _).trans ((le_max_left _ _).trans hjN)
  have hj3 : 2*p ≤ N j := (le_max_left _ _).trans ((le_max_right _ _).trans hjN)
  have hj4 : (Z.toReal+1)/C ≤ N j := (le_max_right _ _).trans ((le_max_right _ _).trans hjN)
  have hE := bad_exponent hb hp0 hbad j hj2 hj3
  have hExp : N j ≤ upperTerm β b p t j := by
    unfold upperTerm
    linarith only [hE,Real.add_one_le_exp ((β/p-t)*w j^2+(b/p)*w j-N j)]
  have hlow := lower_norm hβ hb hp0 ht.le htβ j hj1
  change ENNReal.ofReal (C * upperTerm β b p t j) ≤ Z at hlow
  have hlow' := (ENNReal.ofReal_le_iff_le_toReal hZ).1 hlow
  have hjmul := (div_le_iff₀ hC).1 hj4
  have hcontr := mul_le_mul_of_nonneg_left hExp hC.le
  nlinarith only [hlow',hjmul,hcontr]
theorem one_dim_thresholds (gauss : GaussianCosIntegral) {β : ℝ} (hβ : 0 < β)
    {p t : ℝ} (hp : 1 ≤ p) (ht : 0 < t) :
    (LP p (heat t (g β 0)) ↔ β ≤ p*t) ∧
    (LP p (heat t (g β 1)) ↔ β < p*t) := by
  rw [heat_sum gauss β 0 ht,heat_sum gauss β 1 ht]
  constructor
  · constructor
    · intro h
      by_contra! hbad
      exact U_not_integrable hβ (by norm_num) hp ht (Or.inl hbad) h
    · intro h
      apply U_integrable gauss hβ (by norm_num) hp ht.le
      rcases lt_or_eq_of_le h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.symm,rfl⟩
  · constructor
    · intro h
      by_contra! hbad
      apply U_not_integrable (b:=1) hβ (by norm_num) hp ht _ h
      rcases lt_or_eq_of_le hbad with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h',rfl⟩
    · intro h
      exact U_integrable gauss hβ (by norm_num) hp ht.le (Or.inl h)
end
end BCI
