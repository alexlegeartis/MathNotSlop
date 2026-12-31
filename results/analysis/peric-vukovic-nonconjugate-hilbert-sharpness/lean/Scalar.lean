import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
namespace PV
open Real

noncomputable def conj (p : ℝ) : ℝ := (1-p⁻¹)⁻¹
noncomputable def lam (p q : ℝ) := 2-p⁻¹-q⁻¹
noncomputable def rr (p q : ℝ) := (lam p q)⁻¹
noncomputable def C (p : ℝ) : ℝ := Real.sqrt (p ^ p⁻¹ / (conj p) ^ ((conj p)⁻¹))
noncomputable def factor (p q : ℝ) : ℝ := C p * C q * C (rr p q)

theorem inv_range {p : ℝ} (hp : 1<p) : 0 < p⁻¹ ∧ p⁻¹ < 1 := by
  constructor
  · positivity
  · simpa using (inv_lt_one_of_one_lt₀ hp)

theorem conj_range {p : ℝ} (hp : 1<p) : 1 < conj p := by
  have hh := inv_range hp
  unfold conj
  exact one_lt_inv₀ (by linarith : 0 < 1-p⁻¹) |>.mpr (by linarith)

theorem conj_inv (p : ℝ) : (conj p)⁻¹ = 1-p⁻¹ := by simp [conj]

theorem lam_range {p q : ℝ} (hp : 1<p) (hq : 1<q) (hs : 1 < p⁻¹+q⁻¹) :
    0 < lam p q ∧ lam p q < 1 := by
  have h1 := inv_range hp
  have h2 := inv_range hq
  unfold lam
  constructor <;> linarith

theorem rr_range {p q : ℝ} (hp : 1<p) (hq : 1<q) (hs : 1 < p⁻¹+q⁻¹) : 1 < rr p q := by
  obtain ⟨hl,hh⟩ := lam_range hp hq hs
  unfold rr
  exact (one_lt_inv₀ hl).mpr hh

theorem rr_inv (p q : ℝ) : (rr p q)⁻¹ = lam p q := by simp [rr]

theorem triple_relation (p q : ℝ) : p⁻¹ + q⁻¹ + (rr p q)⁻¹ = 2 := by rw [rr_inv]; unfold lam; ring

theorem C_pos {p : ℝ} (hp : 1<p) : 0 < C p := by
  have hcp := conj_range hp
  unfold C
  positivity

theorem C_log {p : ℝ} (hp : 1<p) :
    Real.log (C p) = ((1-p⁻¹)*Real.log (1-p⁻¹) - p⁻¹*Real.log (p⁻¹))/2 := by
  have hp0 : 0<p := by linarith
  have hq0 : 0<conj p := by have := conj_range hp; linarith
  have ha := inv_range hp
  unfold C
  rw [Real.log_sqrt (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_rpow hp0, Real.log_rpow hq0, conj_inv, conj]
  rw [Real.log_inv, Real.log_inv]
  ring

theorem entropy_strict (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hs : a+b+c=1) :
    a*Real.log a+b*Real.log b+c*Real.log c <
      (1-a)*Real.log (1-a)+(1-b)*Real.log (1-b)+(1-c)*Real.log (1-c) := by
  have ha1 : 0<1-a := by linarith
  have hb1 : 0<1-b := by linarith
  have hc1 : 0<1-c := by linarith
  have ha' : a < (1-b)*(1-c) := by nlinarith [mul_pos hb hc]
  have hb' : b < (1-a)*(1-c) := by nlinarith [mul_pos ha hc]
  have hc' : c < (1-a)*(1-b) := by nlinarith [mul_pos ha hb]
  have h1 := mul_lt_mul_of_pos_left (Real.log_lt_log ha ha') ha
  have h2 := mul_lt_mul_of_pos_left (Real.log_lt_log hb hb') hb
  have h3 := mul_lt_mul_of_pos_left (Real.log_lt_log hc hc') hc
  rw [Real.log_mul (by positivity) (by positivity)] at h1 h2 h3
  have hbc : (b+c)=1-a := by linarith
  have hac : (a+c)=1-b := by linarith
  have hab : (a+b)=1-c := by linarith
  calc
    _ < a*(Real.log (1-b)+Real.log (1-c))+
          b*(Real.log (1-a)+Real.log (1-c))+
          c*(Real.log (1-a)+Real.log (1-b)) := by linarith
    _ = _ := by
      calc
        _ = (b+c)*Real.log (1-a)+(a+c)*Real.log (1-b)+(a+b)*Real.log (1-c) := by ring
        _ = _ := by rw [hbc,hac,hab]

theorem factor_strict {p q : ℝ} (hp : 1<p) (hq : 1<q) (hs : 1 < p⁻¹+q⁻¹) :
    0 < factor p q ∧ factor p q < 1 := by
  have hr := rr_range hp hq hs
  have hpos : 0 < factor p q := mul_pos (mul_pos (C_pos hp) (C_pos hq)) (C_pos hr)
  refine ⟨hpos,?_⟩
  have hp' := inv_range hp
  have hq' := inv_range hq
  have hr' := inv_range hr
  have he := entropy_strict (1-p⁻¹) (1-q⁻¹) (1-(rr p q)⁻¹)
    (by linarith) (by linarith) (by linarith) (by have := triple_relation p q; linarith)
  have hl : Real.log (factor p q) < Real.log 1 := by
    unfold factor
    rw [Real.log_mul (mul_ne_zero (C_pos hp).ne' (C_pos hq).ne') (C_pos hr).ne',
      Real.log_mul (C_pos hp).ne' (C_pos hq).ne',
      C_log hp,C_log hq,C_log hr,Real.log_one]
    have hpp : 1-(1-p⁻¹)=p⁻¹ := by ring
    have hqq : 1-(1-q⁻¹)=q⁻¹ := by ring
    have hrr : 1-(1-(rr p q)⁻¹)=(rr p q)⁻¹ := by ring
    rw [hpp,hqq,hrr] at he
    linarith
  exact (Real.log_lt_log_iff hpos (by norm_num)).mp hl

noncomputable def ax (p q s A1 A2 : ℝ) := p⁻¹+(1-s)*(1-q⁻¹)+A1-A2
noncomputable def ay (p q s A1 A2 : ℝ) := q⁻¹+(1-s)*(1-p⁻¹)+A2-A1
noncomputable def alpha (q A2 : ℝ) := conj q*A2

theorem sum_a (p q s A1 A2 : ℝ) :
    ax p q s A1 A2 + ay p q s A1 A2 = 2-s*lam p q := by unfold ax ay lam; ring

theorem ay_relation {p q s A1 A2 : ℝ} (hp : 1<p) (hq : 1<q)
    (hrel : conj p*A1+conj q*A2=2-s) :
    1-ay p q s A1 A2 = lam p q*(1-alpha q A2) := by
  have hp' := inv_range hp
  have hq' := inv_range hq
  have ha : 1-p⁻¹ ≠ 0 := by linarith
  have hb : 1-q⁻¹ ≠ 0 := by linarith
  have h1 : A1 = (1-p⁻¹)*(2-s-conj q*A2) := by
    have h2 : conj p * A1 = 2-s-conj q*A2 := by linarith
    rw [conj] at h2
    calc
      A1 = (1-p⁻¹)*((1-p⁻¹)⁻¹*A1) := by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
      _ = _ := by rw [h2]
  have h2 : (1-q⁻¹)*(conj q*A2) = A2 := by
    unfold conj
    rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul]
  unfold ay lam alpha
  rw [h1]
  nlinarith [h2]

theorem alpha_range {q s A2 : ℝ} (hq : 1<q)
    (ha : (1-s)/conj q < A2) (hb : A2 < 1/conj q) :
    1-s < alpha q A2 ∧ alpha q A2 < 1 := by
  have h : 0<conj q := by have := conj_range hq; linarith
  unfold alpha
  constructor
  · have := (div_lt_iff₀ h).mp ha
    nlinarith
  · have := (lt_div_iff₀ h).mp hb
    nlinarith

end PV
