import PowerCalc
import NSGap
open Real Set Filter
open scoped Classical Topology
namespace Seiffert
noncomputable section

theorem sumPow_ge_two {a t:ℝ} (ha:a<0) (ht:0≤t) (hu:t<1) : 2≤sumPow a t := by
  have hm : MonotoneOn (sumPow a) (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · intro s hs; exact (sumPow_deriv a (by linarith [hs.1]) (lt_of_le_of_lt hs.2 hu)).differentiableAt.continuousAt.continuousWithinAt
    · intro s hs; rw [interior_Icc] at hs
      exact (sumPow_deriv a (by linarith [hs.1]) (lt_trans hs.2 hu)).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs
      rw [(sumPow_deriv a (by linarith [hs.1]) (lt_trans hs.2 hu)).deriv]
      exact mul_nonneg_of_nonpos_of_nonpos ha.le (diffPow_neg (a:=a-1) (by linarith) hs.1 (lt_trans hs.2 hu)).le
  have hh := hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simpa [sumPow,one_add_one_eq_two] using hh

theorem Bt_lower {r t:ℝ} (hr:1<r) (hr':r<2) (ht:0≤t) (hu:t<1) : r*(r-1)*t≤Bt r t := by
  let C:=r*(r-1)
  have hC : 0<C := by dsimp [C]; positivity
  let f : ℝ→ℝ := fun s => Bt r s-C*s
  have hf (s:ℝ) (hl:-1<s) (hu:s<1) : HasDerivAt f (Btt r s-C) s := by
    have H := (Bt_deriv r hl hu).sub ((hasDerivAt_id s).const_mul C)
    convert H using 1 <;> try rfl
    simp
  have hm : MonotoneOn f (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · intro s hs; exact (hf s (by linarith [hs.1]) (lt_of_le_of_lt hs.2 hu)).differentiableAt.continuousAt.continuousWithinAt
    · intro s hs; rw [interior_Icc] at hs; exact (hf s (by linarith [hs.1]) (lt_trans hs.2 hu)).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs
      rw [(hf s (by linarith [hs.1]) (lt_trans hs.2 hu)).deriv]
      have H := sumPow_ge_two (a:=r-2) (by linarith) hs.1.le (lt_trans hs.2 hu)
      unfold Btt
      dsimp [C] at *
      nlinarith [mul_nonneg hC.le (sub_nonneg.mpr H)]
  have hh := hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have h0 : f 0=0 := by simp [f,Bt,diffPow]
  rw [h0] at hh
  dsimp [f,C] at hh
  linarith

theorem B_lower {r t:ℝ} (hr:1<r) (hr':r<2) (ht:0≤t) (hu:t<1) : 1+r*(r-1)/2*t^2≤B r t := by
  let C:=r*(r-1)/2
  let f : ℝ→ℝ := fun s => B r s-C*s^2
  have hf (s:ℝ) (hl:-1<s) (hu:s<1) : HasDerivAt f (Bt r s-2*C*s) s := by
    have H := (B_deriv r hl hu).sub (((hasDerivAt_id s).pow 2).const_mul C)
    convert H using 1 <;> try rfl
    simp; ring
  have hm : MonotoneOn f (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · intro s hs; exact (hf s (by linarith [hs.1]) (lt_of_le_of_lt hs.2 hu)).differentiableAt.continuousAt.continuousWithinAt
    · intro s hs; rw [interior_Icc] at hs; exact (hf s (by linarith [hs.1]) (lt_trans hs.2 hu)).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs
      rw [(hf s (by linarith [hs.1]) (lt_trans hs.2 hu)).deriv]
      have H := Bt_lower hr hr' hs.1.le (lt_trans hs.2 hu)
      dsimp [C]; linarith
  have hh := hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have h0 : f 0=1 := by simp [f,B_zero]
  rw [h0] at hh
  dsimp [f,C] at hh; linarith

def L (y:ℝ) : ℝ := 1+y/3-y^2/27

theorem L_pos {y:ℝ} (hy:0≤y) (hu:y≤1) : 0<L y := by unfold L; nlinarith [mul_nonneg hy (sub_nonneg.mpr hu)]

theorem L_poly {y:ℝ} (hy:0≤y) (hu:y≤1) : (L y)^5≤(1+5*y/9)^3 := by
  have he : 14348907*((1+5*y/9)^3-(L y)^5) = y^3*(y^7-45*y^6+675*y^5-2430*y^4-25515*y^3+137781*y^2+688905*y+688905) := by unfold L; ring
  have hP : 0≤y^7-45*y^6+675*y^5-2430*y^4-25515*y^3+137781*y^2+688905*y+688905 := by
    linarith [pow_le_one₀ (n:=6) hy hu,pow_le_one₀ (n:=4) hy hu,pow_le_one₀ (n:=3) hy hu,pow_nonneg hy 7,pow_nonneg hy 5,pow_nonneg hy 2]
  nlinarith [mul_nonneg (pow_nonneg hy 3) hP]

theorem M_NS_lower {t:ℝ} (ht:0<t) (hu:t<1) : L (t^2)≤M (5/3) t := by
  have hy : 0≤t^2 := sq_nonneg t
  have hy' : t^2≤1 := by nlinarith [mul_pos (sub_pos.mpr hu) (show 0<1+t by linarith)]
  have hb := B_lower (r:=5/3) (by norm_num) (by norm_num) ht.le hu
  have hB : 0≤B (5/3) t := (B_pos (5/3) (by linarith) hu).le
  have hM := (M_pos (5/3) ht.le hu).le
  have hpow : (M (5/3) t)^5=(B (5/3) t)^3 := by
    rw [M,if_neg (by norm_num : (5/3:ℝ)≠0),←Real.rpow_natCast,←Real.rpow_mul hB]
    norm_num
  apply le_of_not_gt
  intro hlt
  have HH := pow_lt_pow_left₀ hlt hM (by norm_num : (5:ℕ)≠0)
  rw [hpow] at HH
  have hh := L_poly hy hy'
  have hb' : 1+5*t^2/9≤B (5/3) t := by linarith
  have hB3 := pow_le_pow_left₀ (by positivity : 0≤1+5*t^2/9) hb' 3
  linarith

def D (y:ℝ) : ℝ := 1+y/6-y^2/54

theorem D_pos {y:ℝ} (hy:0≤y) (hu:y≤1) : 0<D y := by unfold D; nlinarith [mul_nonneg hy (sub_nonneg.mpr hu)]

theorem NS_compare_deriv {t:ℝ} (ht:0≤t) (hu:t≤1) :
    HasDerivAt (fun t => asinh t-t/D (t^2)) (1/√(1+t^2)-(1-t^2/6+t^4/18)/(D (t^2))^2) t := by
  have hD : 0<D (t^2) := D_pos (sq_nonneg t) (pow_le_one₀ ht hu)
  have hd := ((hasDerivAt_const t (1:ℝ)).add (((hasDerivAt_id t).pow 2).div_const 6)).sub (((hasDerivAt_id t).pow 4).div_const 54)
  have hd' : HasDerivAt (fun x => D (x^2)) (2*t/6-4*t^3/54) t := by
    convert hd using 1 <;> try rfl
    · funext x; unfold D; simp <;> ring
    · simp <;> ring
  have H := (asinh_deriv t).sub ((hasDerivAt_id t).div hd' hD.ne')
  convert H using 1 <;> try rfl
  simp only [id_eq,one_mul]
  unfold D at *
  field_simp [hD.ne']
  ring

theorem NS_strict {t:ℝ} (ht:0<t) (hu:t<1) : NS t < (1+M (5/3) t)/2 := by
  let f : ℝ→ℝ := fun t => asinh t-t/D (t^2)
  have hm : StrictMonoOn f (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 t)
    · intro s hs; exact (NS_compare_deriv hs.1 (hs.2.trans hu.le)).differentiableAt.continuousAt.continuousWithinAt
    · intro s hs; rw [interior_Icc] at hs
      rw [(NS_compare_deriv hs.1.le (hs.2.le.trans hu.le)).deriv]
      have hgap := ns_gap (y:=s^2) (pow_pos hs.1 2) (pow_le_one₀ hs.1.le (hs.2.le.trans hu.le))
      unfold D; rw [show (s^2)^2=s^4 by ring] at hgap ⊢
      exact sub_pos.mpr hgap
  have hh := hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  have h0 : f 0=0 := by simp [f,D,asinh_zero]
  rw [h0] at hh
  have hD := D_pos (sq_nonneg t) (pow_le_one₀ ht.le hu.le)
  have ha := asinh_pos ht
  have hlt : NS t<D (t^2) := by
    rw [NS_eq ht]
    apply (div_lt_iff₀ ha).2
    have H := (div_lt_iff₀ hD).1 (show t/D (t^2)<asinh t by dsimp [f] at hh; linarith)
    nlinarith
  have hBound := M_NS_lower ht hu
  unfold L at hBound
  exact hlt.trans_le (by unfold D; linarith)

end
end Seiffert
