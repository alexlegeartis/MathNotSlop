import LowerMechanism
namespace OSP.HeilbronnRounding
open scoped BigOperators

theorem rounded_from_arc {ι : Type*} [Fintype ι] [Nonempty ι]
    (q w : ι→ℝ) (s : Finset ι) {e : ℝ} (he : 0≤e) (he1 : e≤1)
    (hnd : ¬4∣Fintype.card ι)
    (hW : ∑ i,w i=4) (hq : ∀ i, q i≤w i)
    (hδ : (4-∑ i,q i)/2≤2*e)
    (hNear : |(∑ i∈s,w i)-1|≤2*Real.sqrt ((4-∑ i,q i)/2))
    (hL1 : (∑ i,|q i-4/(Fintype.card ι:ℝ)|)≤12*Real.sqrt e) :
    1/(1225*(Fintype.card ι:ℝ)^2)≤e := by
  classical
  let n : ℝ := Fintype.card ι
  let δ : ℝ := (4-∑ i,q i)/2
  have hn : 0<n := by change 0<(Fintype.card ι:ℝ); exact_mod_cast (Fintype.card_pos (α:=ι))
  have hd : 0≤δ := by
    have P : ∑ i,q i ≤ ∑ i,w i := Finset.sum_le_sum (fun i _=>hq i)
    dsimp [δ]; linarith only [P,hW]
  have Q : (∑ i∈s,w i)-(∑ i∈s,q i) ≤ 2*δ := by
    rw [← Finset.sum_sub_distrib]
    have A := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun i _ _ => sub_nonneg.mpr (hq i))
    simp only [Finset.sum_sub_distrib,hW] at A ⊢
    exact A.trans_eq (by dsimp [δ]; ring)
  have Q0 : 0≤(∑ i∈s,w i)-(∑ i∈s,q i) := by
    rw [←Finset.sum_sub_distrib]
    exact Finset.sum_nonneg (fun i _=>sub_nonneg.mpr (hq i))
  have hD : |1-(∑ i∈s,q i)|≤2*Real.sqrt δ+2*δ := by
    exact (abs_sub_le _ (∑ i∈s,w i) _).trans (add_le_add
      (by rw [abs_sub_comm]; exact hNear) (by rw [abs_of_nonneg Q0]; exact Q))
  have E : |(∑ i∈s,q i)-4*(s.card:ℝ)/n|≤ 12*Real.sqrt e := by
    have R : (∑ i∈s,q i)-4*(s.card:ℝ)/n = ∑ i∈s,(q i-4/n) := by
      rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
      ring
    rw [R]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun i _ _ => abs_nonneg (q i-4/n))).trans hL1)
  have hroot : Real.sqrt δ ≤ (3/2)*Real.sqrt e := by
    have Z : 0≤(3/2)*Real.sqrt e := by positivity
    refine le_of_pow_le_pow_left₀ (show (2:ℕ) ≠ 0 by decide) Z ?_
    rw [mul_pow,Real.sq_sqrt hd,Real.sq_sqrt he]
    linarith only [hδ,he,show δ=(4-∑ i,q i)/2 from rfl]
  have hsmall : e≤Real.sqrt e := by
    have H := Real.sqrt_le_sqrt he1
    rw [Real.sqrt_one] at H
    have R := Real.sq_sqrt he
    nlinarith only [R,mul_nonneg (Real.sqrt_nonneg e) (sub_nonneg.mpr H)]
  have H : 1/n≤35*Real.sqrt e := by
    have V := ((abs_sub_le (1:ℝ) (∑ i∈s,q i) (4*(s.card:ℝ)/n)).trans (add_le_add hD E))
    exact (integer_step_gap (k:=s.card) Fintype.card_pos hnd).trans
      (V.trans (by linarith only [hsmall,hroot,hδ,show δ=(4-∑ i,q i)/2 from rfl,
        Real.sqrt_nonneg e]))
  have H' : (1/n)^2≤(35*Real.sqrt e)^2 := by gcongr
  rw [mul_pow,Real.sq_sqrt he] at H'
  have F : (1/n)^2/1225=1/(1225*n^2) := by field_simp
  rw [← F]
  exact (div_le_iff₀ (by norm_num)).2 (by nlinarith only [H'])

#print axioms rounded_from_arc
end OSP.HeilbronnRounding
