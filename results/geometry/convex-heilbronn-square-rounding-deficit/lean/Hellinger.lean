import Stability

namespace OSP.HeilbronnRounding
open scoped BigOperators

theorem sqrt_mean_from_product {ι : Type*} (s : Finset ι) (z : ι→ℝ)
    (hs : s.Nonempty) (hz : ∀i∈s,0≤z i) {a : ℝ} (ha : 0≤a)
    (hprod : a^s.card ≤ ∏ i∈s,z i) :
    (s.card:ℝ)*Real.sqrt a ≤ ∑ i∈s,Real.sqrt (z i) := by
  have hcard : 0<(s.card:ℝ) := by exact_mod_cast hs.card_pos
  have hp : ∏ i∈s,Real.sqrt (z i) = Real.sqrt (∏ i∈s,z i) := by
    simp only [Real.sqrt_eq_rpow]
    rw [← Real.finsetProd_rpow _ _ hz]
  have hP : 0≤∏ i∈s,z i := Finset.prod_nonneg hz
  have H := geometric_cap s (fun i => Real.sqrt (z i)) hs (fun _ _ => Real.sqrt_nonneg _)
  rw [hp] at H
  have M := Real.rpow_le_rpow (Real.sqrt_nonneg _)
    (Real.sqrt_le_sqrt hprod) (by positivity : 0≤1/(s.card:ℝ))
  have E : (Real.sqrt (a^s.card))^(1/(s.card:ℝ)) = Real.sqrt a := by
    rw [Real.sqrt_eq_rpow (a^s.card), ← Real.rpow_mul (pow_nonneg ha _) ,
      ← Real.rpow_natCast_mul ha, Real.sqrt_eq_rpow a]
    congr 1
    field_simp
  rw [E] at M
  simpa [mul_comm] using (le_div_iff₀ hcard).mp (M.trans H)

theorem normalized_l1_stability {ι : Type*} (s : Finset ι) (z : ι→ℝ)
    (hs : s.Nonempty) (hz : ∀i∈s,0≤z i) {e : ℝ} (he : 0≤e) (he1 : e≤1)
    (hsum : (∑ i∈s,z i)≤(s.card:ℝ))
    (hprod : (1-e)^s.card ≤ ∏ i∈s,z i) :
    (∑ i∈s,|z i-1|)≤3*(s.card:ℝ)*Real.sqrt e := by
  let r : ι→ℝ := fun i => Real.sqrt (z i)
  let n : ℝ := s.card
  have hn : 0≤n := by positivity
  have hr : ∀i∈s, r i ^ 2=z i := fun i hi => Real.sq_sqrt (hz i hi)
  have hr0 : ∀i, 0≤r i := fun i => Real.sqrt_nonneg _
  have hb : 1-e≤Real.sqrt (1-e) := by
    have E := Real.sq_sqrt (sub_nonneg.mpr he1)
    nlinarith [Real.sqrt_nonneg (1-e),Real.sqrt_le_sqrt (show 1-e≤1 by linarith)]
  have hroot : n*(1-e) ≤ ∑ i∈s,r i :=
    (mul_le_mul_of_nonneg_left hb hn).trans
      (sqrt_mean_from_product s z hs hz (sub_nonneg.mpr he1) hprod)
  have hminus : (∑ i∈s,(r i-1)^2) ≤ 2*n*e := by
    have E : (∑ i∈s,(r i-1)^2) = (∑ i∈s,z i) - 2*(∑ i∈s,r i) + n := by
      calc
        _ = ∑ i∈s,(z i - 2*r i + 1) := by
          apply Finset.sum_congr rfl
          intro i hi
          linarith [show (r i-1)^2=(r i)^2-2*r i+1 by ring,hr i hi]
        _ = _ := by simp [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum,n]
    rw [E]
    linarith only [hsum,hroot,show n*(1-e)=n-n*e by ring]
  have hplus : (∑ i∈s,(r i+1)^2) ≤ 4*n := by
    calc
      _ ≤ ∑ i∈s,2*(z i+1) := by
        apply Finset.sum_le_sum
        intro i hi
        nlinarith only [sq_nonneg (r i-1),hr i hi]
      _ = 2*((∑ i∈s,z i)+n) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp [n]
      _ ≤ _ := by linarith only [hsum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i=>|r i-1|) (fun i=>r i+1)
  have ht : ∀i∈s, |r i - 1| * (r i + 1) = |z i - 1| := by
    intro i hi
    rw [← abs_of_nonneg (show 0≤r i+1 by linarith [hr0 i]), ← abs_mul]
    congr 1
    nlinarith only [hr i hi]
  have hcs' : (∑ i∈s,|z i-1|)^2≤(∑ i∈s,(r i-1)^2)*∑ i∈s,(r i+1)^2 := by
    simp only [sq_abs] at hcs
    rwa [Finset.sum_congr rfl ht] at hcs
  have hsquare : (∑ i∈s,|z i-1|)^2≤(3*n*Real.sqrt e)^2 :=
    hcs'.trans ((mul_le_mul hminus hplus (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
    (by rw [mul_pow,Real.sq_sqrt he]; nlinarith only [mul_nonneg (sq_nonneg n) he]))
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsquare

#print axioms sqrt_mean_from_product
#print axioms normalized_l1_stability
end OSP.HeilbronnRounding
