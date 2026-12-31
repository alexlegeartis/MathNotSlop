import Expect
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset
namespace Janson
noncomputable section

theorem rec_count_exp (a : ℝ≥0∞) (ha : a≤1) (r : DLaw ℕ) (n : ℕ) :
    expect (iid (recLaw a ha r) n) (fun z=>(1/2:ℝ≥0∞)^(revealedCount z))=((1-a)+a*(1/2))^n := by
  let f : ℕ→ℝ≥0∞ := fun z=>if z=0 then 1 else 1/2
  have E (z : Fin n→ℕ) : (1/2:ℝ≥0∞)^(revealedCount z)=∏ i,f (z i) := by
    unfold revealedCount
    rw [← prod_pow_eq_pow_sum]
    apply prod_congr rfl
    intro i hi
    by_cases h:z i=0 <;> simp [f,h]
  rw [show (fun z : Fin n→ℕ => (1/2:ℝ≥0∞)^(revealedCount z))=(fun z=>∏ i,f (z i)) from funext E]
  rw [expect_iid_prod]
  congr 1
  unfold expect
  change (∑' z : ℕ,oneRec a r z*f z)=_
  rw [tsum_nat_head]
  simp only [oneRec,f,if_true,mul_one,Nat.succ_ne_zero,if_false]
  simp_rw [mul_assoc,ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,r.total,one_mul]

theorem bernoulli_inverse_bound (x : ℝ) (hx : 0≤x) (hx1 : x≤1) (n : ℕ) :
    (1-x)^n*(1+(n:ℝ)*x)≤1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have H : (1-x)*(1+((n:ℝ)+1)*x)≤1+(n:ℝ)*x := by nlinarith [mul_nonneg (by positivity : 0≤(n:ℝ)+1) (sq_nonneg x)]
    calc
      _ = (1-x)^n*((1-x)*(1+((n:ℝ)+1)*x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left H (pow_nonneg (sub_nonneg.mpr hx1) _)
      _ ≤ _ := ih

theorem count_low_bound (a : ℝ≥0∞) (ha : a<1) (r : DLaw ℕ) (n j : ℕ) :
    ((iid (recLaw a ha.le r) n).prob {z | revealedCount z<j}).toReal≤(2:ℝ)^j/(1+(n:ℝ)*a.toReal/2) := by
  let P := iid (recLaw a ha.le r) n
  let f : (Fin n→ℕ)→ℝ≥0∞ := fun z=>(1/2:ℝ≥0∞)^(revealedCount z)
  have incl : {z : Fin n→ℕ | revealedCount z<j}⊆{z | (1/2:ℝ≥0∞)^j≤f z} := by
    intro z hz
    exact pow_le_pow_right_of_le_one' (by norm_num : (1/2:ℝ≥0∞)≤1) hz.le
  have H := (prob_le P incl).trans (markov_prob P f (pow_ne_zero _ (by norm_num : (1/2:ℝ≥0∞)≠0)) (by simp : (1/2:ℝ≥0∞)^j≠⊤))
  have HE := rec_count_exp a ha.le r n
  change expect P f=_ at HE
  rw [HE] at H
  have ha0 : 0≤a.toReal := ENNReal.toReal_nonneg
  have ha1 : a.toReal≤1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha.le
  have Hfin : ((1-a)+a*(1/2):ℝ≥0∞)≠⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.sub_ne_top ENNReal.one_ne_top,ENNReal.mul_ne_top (ne_top_of_lt ha) (by simp)⟩
  have Hfin' : (((1-a)+a*(1/2))^n/(1/2:ℝ≥0∞)^j)≠⊤ := by
    rw [div_eq_mul_inv]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top Hfin) (ENNReal.inv_ne_top.mpr (pow_ne_zero _ (by norm_num : (1/2:ℝ≥0∞)≠0)))
  have Hr := ENNReal.toReal_mono Hfin' H
  rw [ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_pow,ENNReal.toReal_add (ENNReal.sub_ne_top ENNReal.one_ne_top) (ENNReal.mul_ne_top (ne_top_of_lt ha) (by simp)),
    ENNReal.toReal_sub_of_le ha.le ENNReal.one_ne_top,ENNReal.toReal_mul,ENNReal.toReal_one] at Hr
  norm_num at Hr
  have B := bernoulli_inverse_bound (a.toReal/2) (by positivity) (by linarith) n
  have B' : (1-a.toReal/2)^n≤1/(1+(n:ℝ)*a.toReal/2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [show (1+(n:ℝ)*a.toReal/2)=1+(n:ℝ)*(a.toReal/2) by ring]
    exact B
  apply Hr.trans
  rw [show 1-a.toReal+a.toReal*(1/2:ℝ)=1-a.toReal/2 by ring]
  calc
    _ ≤ (1/(1+(n:ℝ)*a.toReal/2))/(1/2:ℝ)^j := div_le_div_of_nonneg_right B' (by positivity)
    _ = _ := by rw [div_pow]; field_simp; ring

end
end Janson

