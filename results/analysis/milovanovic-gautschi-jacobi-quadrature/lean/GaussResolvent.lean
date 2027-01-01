import MeasurePoly
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
open MeasureTheory Set Filter Polynomial
namespace JacobiQuad
noncomputable section

lemma square_rp_deg (s : Finset ℝ) : (rp s^2).natDegree=2*s.card := by
  rw [(rp_monic s).natDegree_pow,rp_deg]

/-- Gaussian exactness on the divided difference of the two vanishing polynomials. -/
theorem res_identity {μ : Measure ℝ} (D : IntervalMeasure μ) {s : Finset ℝ} (G : Gauss μ s)
    (hs : 0<s.card) (hS : ∀ v∈s, v∈Ioo (0:ℝ) 1) {F : ℝ[X]}
    (hd : F.natDegree≤2*s.card) (hF : ∀ v∈s, F.eval v=0) {z : ℝ} (hz : z<0 ∨ 1<z) :
    ((rp s).eval z)^2 * (∫ x, F.eval x/|z-x| ∂μ) =
      F.eval z * (∫ x, (rp s).eval x^2/|z-x| ∂μ) := by
  obtain ⟨R,hR,HR⟩ := cancel_at (P:=rp s) (F:=F) (z:=z)
    (show 0<2*s.card by omega) (by rw [square_rp_deg]) hd
  have H (x : ℝ) :
      ((rp s).eval z)^2*F.eval x-F.eval z*(rp s).eval x^2=(x-z)*R.eval x := by
    have H := congrArg (Polynomial.eval x) HR
    simpa only [eval_sub,eval_mul,eval_C,eval_pow,eval_X] using H
  have Rzero : ∀ v∈s, R.eval v=0 := by
    intro v hv
    have hvz : v ≠ z := by rcases hz with hh|hh <;> have H' := hS v hv <;> linarith [H'.1,H'.2]
    have hP : (rp s).eval v=0 := (rp_eval_zero_iff s v).mpr hv
    have hh := H v
    rw [hF v hv,hP,mul_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero,sub_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (sub_ne_zero.mpr hvz)
  have IR := gauss_zero G R hR Rzero
  have IF := res_integrable D F hz
  have IP : Integrable (fun x => (rp s).eval x^2/|z-x|) μ := by
    exact (res_integrable D (rp s^2) hz).congr (Filter.Eventually.of_forall fun x => by dsimp; rw [eval_pow])
  have eq :
      ((rp s).eval z)^2 * (∫ x,F.eval x/|z-x| ∂μ) -
        F.eval z * (∫ x,(rp s).eval x^2/|z-x| ∂μ) =
      ∫ x, (((rp s).eval z)^2*F.eval x-F.eval z*(rp s).eval x^2)/|z-x| ∂μ := by
    rw [← integral_const_mul,← integral_const_mul,← integral_sub (IF.const_mul _) (IP.const_mul _)]
    apply integral_congr_ae
    filter_upwards with x
    ring
  apply sub_eq_zero.mp
  rw [eq]
  rcases hz with hz|hz
  · have E :
        (∫ x, (((rp s).eval z)^2*F.eval x-F.eval z*(rp s).eval x^2)/|z-x| ∂μ)
          =∫ x,R.eval x ∂μ := by
      apply integral_congr_ae
      filter_upwards [D.ae01] with x hx
      rw [H,abs_of_neg (by linarith [hx.1] : z-x<0),neg_sub]
      exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr (by linarith [hx.1]))
    rw [E,IR]
  · have E :
        (∫ x, (((rp s).eval z)^2*F.eval x-F.eval z*(rp s).eval x^2)/|z-x| ∂μ)
          =∫ x,-R.eval x ∂μ := by
      apply integral_congr_ae
      filter_upwards [D.ae01] with x hx
      rw [H,abs_of_pos (by linarith [hx.2] : 0<z-x)]
      have hh : z-x≠0 := by linarith [hx.2]
      field_simp
      <;> ring
    rw [E,integral_neg,IR,neg_zero]

theorem res_positive {μ : Measure ℝ} (D : IntervalMeasure μ) {s : Finset ℝ} (G : Gauss μ s)
    (hs : 0<s.card) (hS : ∀ v∈s, v∈Ioo (0:ℝ) 1) {F : ℝ[X]}
    (hd : F.natDegree≤2*s.card) (hF : ∀ v∈s, F.eval v=0) {z : ℝ}
    (hz : z<0 ∨ 1<z) (hP : 0<F.eval z) :
    0<∫ x,F.eval x/|z-x| ∂μ := by
  have E := res_identity D G hs hS hd hF hz
  have H := mul_pos hP (square_res_pos D s hz)
  rw [← E] at H
  exact pos_of_mul_pos_right H (sq_nonneg _)

/-- The quadratic resolvent is the positive sum of the two outside-interval resolvents. -/
theorem quadratic_res_positive {μ : Measure ℝ} (D : IntervalMeasure μ) {s : Finset ℝ}
    (G : Gauss μ s) (hs : 0<s.card) (hS : ∀ v∈s, v∈Ioo (0:ℝ) 1) {F : ℝ[X]}
    (hd : F.natDegree≤2*s.card) (hF : ∀ v∈s, F.eval v=0)
    (hOut : ∀ z, z<0 ∨ 1<z → 0<F.eval z) {r : ℝ} (hr : 0<r) :
    0<∫ x,F.eval x/(r+h x) ∂μ := by
  let d := Real.sqrt (1+4*r)
  have hd2 : d^2=1+4*r := Real.sq_sqrt (by linarith)
  have hd0 : 0≤d := Real.sqrt_nonneg _
  have hd1 : 1<d := by nlinarith
  let zL := (1-d)/2
  let zR := (1+d)/2
  have hl : zL<0 := by dsimp [zL]; linarith
  have hh : 1<zR := by dsimp [zR]; linarith
  have hdiff : 0<zR-zL := by linarith
  have I1 := res_integrable D F (Or.inl hl)
  have I2 := res_integrable D F (Or.inr hh)
  have P1 := res_positive D G hs hS hd hF (Or.inl hl) (hOut _ (Or.inl hl))
  have P2 := res_positive D G hs hS hd hF (Or.inr hh) (hOut _ (Or.inr hh))
  have E : (∫ x,F.eval x/(r+h x) ∂μ) =
      (1/(zR-zL))*((∫ x,F.eval x/|zL-x| ∂μ)+(∫ x,F.eval x/|zR-x| ∂μ)) := by
    rw [← integral_add I1 I2,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [D.ae01] with x hx
    rw [abs_of_neg (by linarith [hx.1] : zL-x<0),neg_sub,
      abs_of_pos (by linarith [hx.2] : 0<zR-x)]
    have H : r+h x=(zR-x)*(x-zL) := by
      unfold h zR zL
      nlinarith only [hd2]
    rw [H]
    have H1 : zR-x≠0 := by linarith [hx.2]
    have H2 : x-zL≠0 := by linarith [hx.1]
    field_simp [hdiff.ne',H1,H2]
    <;> ring
  rw [E]
  exact mul_pos (one_div_pos.mpr hdiff) (add_pos P1 P2)

/-- The endpoint u=1 follows from the same degree-exactness cancellation, with no resolvent. -/
theorem monic_gauss_positive {μ : Measure ℝ} (D : IntervalMeasure μ) {s : Finset ℝ}
    (G : Gauss μ s) (hs : 0<s.card) {F : ℝ[X]} (hm : F.Monic)
    (hd : F.natDegree=2*s.card) (hz : ∀ v∈s, F.eval v=0) :
    0<∫ x,F.eval x ∂μ := by
  let R := F-rp s^2
  have hdeg : R.natDegree<2*s.card := monic_diff (by omega) hm ((rp_monic s).pow 2) hd (square_rp_deg s)
  have hR : ∀ v∈s, R.eval v=0 := by
    intro v hv
    simp [R,hz v hv,(rp_eval_zero_iff s v).mpr hv]
  have IR := gauss_zero G R hdeg hR
  unfold R at IR
  simp only [eval_sub,eval_pow] at IR
  have I1 := poly_integrable D F
  have I2 : Integrable (fun x => (rp s).eval x^2) μ := by exact (poly_integrable D (rp s^2)).congr (Filter.Eventually.of_forall fun x => by dsimp; rw [eval_pow])
  rw [integral_sub I1 I2] at IR
  linarith [square_int_pos D s]
end
end JacobiQuad
