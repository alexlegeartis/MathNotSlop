import GaussianNorm
open scoped ENNReal NNReal Topology BigOperators
open MeasureTheory Filter Set
namespace BCI
noncomputable section
theorem correction {β b : ℝ} (hβ : 0 < β) (hb : 0 ≤ b) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    t*w k^2 - t*w k^2/q (R β b k) t ≤ 4*t^2/β := by
  let r := R β b k
  let W := w k
  let Q := q r t
  have hr : 0 < r := R_pos β b k
  have hR : 1 ≤ r := R_one hβ.le hb k
  have hQ : 1 ≤ Q := q_one ht
  have hQpos : 0 < Q := q_pos ht
  have hW : β*W^2 ≤ r := by
    change β*w k^2 ≤ R β b k
    unfold R
    have h := Real.add_one_le_exp (β*w k^2+b*w k)
    nlinarith only [h, mul_nonneg hb (w_pos k).le]
  have hr2 : β*W^2 ≤ r^2 := hW.trans (by nlinarith only [hR,sq_nonneg (r-1)])
  have hdiv : W^2/r^2 ≤ 1/β := by
    apply (div_le_div_iff₀ (by positivity) hβ).2
    simpa [one_mul,mul_comm] using hr2
  have heq : t*W^2-t*W^2/Q = (4*t^2)*(W^2/r^2)/Q := by
    dsimp [Q,q]
    field_simp
    ring
  change t*W^2-t*W^2/Q ≤ _
  rw [heq]
  calc
    _ ≤ 4*t^2*(W^2/r^2) := div_le_self (by positivity) hQ
    _ ≤ 4*t^2*(1/β) := mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = _ := by ring
def upperC (β p t : ℝ) : ℝ :=
  Real.exp (4*t^2/β) * ((Real.sqrt (Real.pi/p)*Real.sqrt (1+4*t))^(1/p))
def upperTerm (β b p t : ℝ) (k : ℕ) : ℝ :=
  Real.exp ((β/p-t)*w k^2+(b/p)*w k-N k)
theorem upperC_pos {β p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) : 0 < upperC β p t := by
  unfold upperC
  positivity
theorem upperTerm_pos (β b p t : ℝ) (k : ℕ) : 0 < upperTerm β b p t k := Real.exp_pos _
theorem upper_packet (gauss : GaussianCosIntegral) {β b p t : ℝ}
    (hβ : 0 < β) (hb : 0 ≤ b) (hp : 0 < p) (ht : 0 ≤ t) (k : ℕ) :
    eLpNorm (u β b t k) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (upperC β p t * upperTerm β b p t k) := by
  let r := R β b k
  let Q := q r t
  have hr : 0 < r := R_pos β b k
  have hQ : 0 < Q := q_pos ht
  have hQone : 1 ≤ Q := q_one ht
  let a := A k * Real.exp (-t*w k^2+4*t^2/β)
  have ha : 0 < a := by dsimp [a]; positivity [A_pos k]
  have hpoint (x : ℝ) : |u β b t k x| ≤
      a*Real.exp (-(x-c β b k)^2/(r^2*Q)) := by
    unfold u evolved
    change |A k / Real.sqrt Q * Real.exp (-t*w k^2/Q-(x-c β b k)^2/(r^2*Q)) *
      Real.cos (w k*(x-c β b k)/Q)| ≤ _
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ A k/Real.sqrt Q by positivity [A_pos k]),
      abs_of_pos (Real.exp_pos _)]
    have hs : A k/Real.sqrt Q ≤ A k := div_le_self (A_pos k).le (sqrt_q_one ht)
    have hcorr := correction hβ hb ht k
    change t*w k^2-t*w k^2/Q ≤ _ at hcorr
    have he : Real.exp (-t*w k^2/Q-(x-c β b k)^2/(r^2*Q)) ≤
      Real.exp (-t*w k^2+4*t^2/β)*Real.exp (-(x-c β b k)^2/(r^2*Q)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [neg_mul, neg_div, neg_div]
      linarith only [hcorr]
    calc
      _ ≤ A k/Real.sqrt Q*Real.exp (-t*w k^2/Q-(x-c β b k)^2/(r^2*Q))*1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity [A_pos k])
      _ ≤ _ := by
        rw [mul_one]
        dsimp [a]
        rw [mul_assoc]
        exact mul_le_mul hs he (Real.exp_nonneg _) (A_pos k).le
  calc
    _ ≤ eLpNorm (fun x : ℝ => a*Real.exp (-(x-c β b k)^2/(r^2*Q))) (ENNReal.ofReal p) volume :=
        eLpNorm_mono_real (fun x => by simpa [Real.norm_eq_abs] using hpoint x)
    _ = ENNReal.ofReal (a*((Real.sqrt (Real.pi/p)*r*Real.sqrt Q)^(1/p))) := by
      change eLpNorm (a • (fun x : ℝ => Real.exp (-(x-c β b k)^2/(r^2*Q)))) _ _ = _
      rw [eLpNorm_const_smul, gaussian_norm_width gauss hp hr hQ, Real.enorm_eq_ofReal ha.le,
        ENNReal.ofReal_mul ha.le]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hQub : Real.sqrt Q ≤ Real.sqrt (1+4*t) :=
        Real.sqrt_le_sqrt (q_upper (R_one hβ.le hb k) ht le_rfl)
      have hh : (Real.sqrt (Real.pi/p)*r*Real.sqrt Q)^(1/p) ≤
          (Real.sqrt (Real.pi/p)*r*Real.sqrt (1+4*t))^(1/p) :=
        Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hQub (by positivity)) (by positivity)
      refine (mul_le_mul_of_nonneg_left hh ha.le).trans_eq ?_
      rw [show Real.sqrt (Real.pi/p)*r*Real.sqrt (1+4*t) =
        (Real.sqrt (Real.pi/p)*Real.sqrt (1+4*t))*r by ring, Real.mul_rpow (by positivity) hr.le]
      have hrad : r^(1/p) = Real.exp ((β*w k^2+b*w k)*(1/p)) := by
        dsimp [r,R]
        rw [Real.exp_mul]
      rw [hrad]
      unfold upperC upperTerm
      dsimp [a]
      unfold A
      rw [Real.exp_add]
      have hex : Real.exp (-N k)*Real.exp (-t*w k^2)*Real.exp ((β*w k^2+b*w k)*(1/p)) =
          Real.exp ((β/p-t)*w k^2+(b/p)*w k-N k) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [← hex]
      ring
end
end BCI
