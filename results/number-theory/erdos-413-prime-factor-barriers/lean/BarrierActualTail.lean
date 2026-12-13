import BarrierTailRate
import BarrierVacancyRate
import BarrierNegligibleScale
import BarrierFactorial
open Filter Topology
open scoped BigOperators
namespace OSP.Erdos413

theorem window_vacancy_positive {ε C : ℝ} (hε : 0<ε) :
    ∀ᶠ x : ℕ in atTop, 0<windowVacancy ε C x := by
  filter_upwards [window_numberLabels_eventually ε hε] with x hm
  unfold windowVacancy
  apply Finset.prod_pos
  intro p hp
  have H := primeWindow_mem_lower hp
  have J : numberLabels ε (scaleL x)<p := by
    change (numberLabels ε (scaleL x))^4<p at H
    exact (by nlinarith only [hm, Nat.le_mul_self (numberLabels ε (scaleL x)),
      Nat.pow_le_pow_right (by omega : 0<numberLabels ε (scaleL x)) (by decide : 2≤4)] :
        numberLabels ε (scaleL x)≤(numberLabels ε (scaleL x))^4).trans_lt H
  have Hp : (0:ℝ)<p := by exact_mod_cast (Nat.zero_le _ |>.trans_lt J)
  rw [sub_pos, div_lt_iff₀ Hp, one_mul]
  exact_mod_cast J

noncomputable def markedWindowMass (ε C : ℝ) (x : ℕ) :=
  ∑ p ∈ primeWindow ε C x, (numberLabels ε (scaleL x):ℝ)/(p:ℝ)

theorem marked_window_mass_rate {ε C : ℝ} (hε : 0<ε) (hC : 0<C) (hm : PrimeHarmonicMertens) :
    Tendsto (fun x : ℕ => markedWindowMass ε C x/(scaleL x)^2) atTop (𝓝 ε) := by
  have T := ((floor_linear_ratio hε).comp scaleL_atTop).mul (window_harmonic_rate hε hC hm)
  rw [mul_one] at T
  refine T.congr ?_
  intro x
  change ((numberLabels ε (scaleL x):ℝ)/scaleL x) *
    ((∑ p ∈ primeWindow ε C x,(1:ℝ)/p)/scaleL x) = _
  rw [div_mul_div_comm, pow_two]
  congr 1
  unfold markedWindowMass
  rw [Finset.mul_sum]
  simp only [mul_one_div]

theorem actual_marked_tail_relative {ε C : ℝ} (hε : 0<ε) (hC : 0<C)
    (hm : PrimeHarmonicMertens) (r : ℕ → ℕ)
    (hr : ∀ᶠ x : ℕ in atTop, 100*(1+ε)*(scaleL x)^2 ≤ (r x:ℝ)) :
    ∀ᶠ x : ℕ in atTop, ∀ P ⊆ primeWindow ε C x,
      (∑ s ∈ P.powersetCard (r x), ∏ p ∈ s, (numberLabels ε (scaleL x):ℝ)/(p:ℝ)) ≤
      (1/2:ℝ)*windowVacancy ε C x := by
  have hq : ∀ᶠ x : ℕ in atTop, 0<(scaleL x)^2 :=
    (scaleL_atTop.eventually_gt_atTop 0).mono fun _ h => pow_pos h _
  have hA : ∀ x : ℕ, 0≤markedWindowMass ε C x :=
    fun x => Finset.sum_nonneg fun p _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ht := factorial_tail_at_scale (markedWindowMass ε C) (fun x => (scaleL x)^2) r ε hε
    hq (Eventually.of_forall hA) (marked_window_mass_rate hε hC hm) hr
  have hV := exp_loss_eventually (window_vacancy_positive (C:=C) hε) hq
    (window_vacancy_rate hε hC hm) 1 zero_lt_one
  filter_upwards [ht,hV,scaleL_atTop.eventually_ge_atTop 1] with x hx hV hxL
  intro P hP
  let w (p : ℕ) := (numberLabels ε (scaleL x):ℝ)/(p:ℝ)
  have hw (p : ℕ) : 0≤w p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hp : (0:ℝ)<(r x).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have Hs : ∑ p ∈ P,w p ≤ markedWindowMass ε C x :=
    Finset.sum_le_sum_of_subset_of_nonneg hP (fun p _ _ => hw p)
  calc
    _ ≤ (∑ p ∈ P,w p)^(r x)/(r x).factorial := by
      exact (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using factorial_esym_le_pow P w (fun p _ => hw p) (r x))
    _ ≤ (markedWindowMass ε C x)^(r x)/(r x).factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun p _ => hw p) Hs _) hp.le
    _ ≤ Real.exp (markedWindowMass ε C x)*(markedWindowMass ε C x)^(r x)/(r x).factorial := by
      apply div_le_div_of_nonneg_right _ hp.le
      exact le_mul_of_one_le_left (pow_nonneg (hA x) _) (Real.one_le_exp_iff.mpr (hA x))
    _ ≤ Real.exp (-(2*(1+ε))*(scaleL x)^2) := hx
    _ ≤ (1/2:ℝ)*Real.exp ((-ε-1)*(scaleL x)^2) := by
      have hB : 1≤(scaleL x)^2 := by nlinarith
      have ht' : 1≤(1+ε)*(scaleL x)^2 := by nlinarith only [hB, mul_nonneg hε.le (sq_nonneg (scaleL x))]
      have hE := Real.exp_le_exp.mpr (show -(2*(1+ε))*(scaleL x)^2 ≤
          -1+(-ε-1)*(scaleL x)^2 by linarith only [ht'])
      rw [Real.exp_add] at hE
      apply hE.trans
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<1/2)]
      linarith only [Real.add_one_le_exp (1:ℝ)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hV.1 (by norm_num)

#print axioms actual_marked_tail_relative
end OSP.Erdos413
