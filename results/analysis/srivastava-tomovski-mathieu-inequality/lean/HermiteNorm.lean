import Boundary
import Mathlib.Analysis.Real.Pi.Bounds

namespace ST
open Set Filter MeasureTheory Polynomial
open scoped ENNReal Topology Polynomial
noncomputable section

/-- External classical Hermite squared norm, exactly DLMF Table 18.3.1.
H_rodrigues proves our polynomial is the physicists' Rodrigues H_n.
No conjectural kernel bound or special parameter inequality is assumed. -/
def HermiteNorm : Prop := ∀ k : ℕ,
    (∫ x : ℝ, (H k x)^2 * Real.exp (-(x^2))) =
      Real.sqrt Real.pi * (2:ℝ)^k * (k.factorial:ℝ)

-- The following elementary weighted square argument was supplied by collaborator II.
-- Apply to the half-line with w = exp(-x²), f = |H_j x|.
theorem weighted_L1_sq {μ : Measure ℝ} {w f : ℝ → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hi : Integrable w μ)
    (h1 : Integrable (fun x => f x * w x) μ)
    (h2 : Integrable (fun x => f x ^ 2 * w x) μ)
    (hw1 : (∫ x, w x ∂μ) ≤ 1) :
    (∫ x, f x * w x ∂μ)^2 ≤ ∫ x, f x ^ 2 * w x ∂μ := by
  let a := ∫ x, f x * w x ∂μ
  have h : (∫ x, (2*a) * (f x * w x) ∂μ) ≤
      ∫ x, f x ^ 2 * w x + a^2 * w x ∂μ := by
    apply integral_mono (h1.const_mul _) (h2.add (hi.const_mul _))
    intro x
    change 2*a*(f x*w x) ≤ f x^2*w x + a^2*w x
    linarith only [mul_nonneg (sq_nonneg (f x-a)) (hw x)]
  rw [integral_add h2 (hi.const_mul _), integral_const_mul, integral_const_mul] at h
  change 2*a*a ≤ _ + a^2 * (∫ x, w x ∂μ) at h
  change a^2 ≤ _
  linarith only [h,mul_le_mul_of_nonneg_left hw1 (sq_nonneg a)]

def L1 (k : ℕ) : ℝ := ∫ x in U, |H k x| *Real.exp (-(x^2))

theorem sqrt_pi_le_two : Real.sqrt Real.pi≤2 := by
  nlinarith [Real.sq_sqrt Real.pi_pos.le,Real.pi_lt_four,Real.sqrt_nonneg Real.pi]

theorem w_integrable : Integrable (fun x : ℝ=>Real.exp (-(x^2))) := by
  simpa only [neg_one_mul] using integrable_exp_neg_mul_sq (b:=1) (by norm_num)

theorem w_half_mass : (∫ x in U, Real.exp (-(x^2))) ≤ 1 := by
  have he := integral_gaussian_Ioi 1
  simp only [neg_one_mul,div_one] at he
  change (∫ x in U, Real.exp (-(x^2))) = Real.sqrt Real.pi/2 at he
  linarith [sqrt_pi_le_two]

theorem H_abs_integrable (k : ℕ) :
    Integrable (fun x=>|H k x| *Real.exp (-(x^2))) := by
  have h := (Pg_integrable (Hp k)).norm
  unfold H
  simpa only [Pg,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)] using h

theorem H_sq_integrable (k : ℕ) :
    Integrable (fun x=>(H k x)^2*Real.exp (-(x^2))) := by
  have he : Pg ((Hp k)^2) = fun x=>(H k x)^2*Real.exp (-(x^2)) := by
    funext x; simp [Pg,H,eval_pow]
  rw [← he]
  exact Pg_integrable _

theorem L1_sq_bound (hn : HermiteNorm) (k : ℕ) :
    (L1 k)^2 ≤ 2*(2:ℝ)^k*(k.factorial:ℝ) := by
  have hi : IntegrableOn (fun x=>|H k x| ^2*Real.exp (-(x^2))) U := by
    simpa only [sq_abs] using (H_sq_integrable k).integrableOn (s:=U)
  have h := weighted_L1_sq (μ:=volume.restrict U) (w:=fun x=>Real.exp (-(x^2)))
    (f:=fun x=>|H k x|) (fun x=>(Real.exp_pos _).le) w_integrable.integrableOn
    (H_abs_integrable k).integrableOn
    hi w_half_mass
  simp only [sq_abs] at h
  have hh := setIntegral_le_integral (s:=U) (H_sq_integrable k)
    (Eventually.of_forall (fun x => (show 0≤(H k x)^2*Real.exp (-(x^2)) by positivity)))
  rw [hn k] at hh
  have hh' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right sqrt_pi_le_two (by positivity : 0≤(2:ℝ)^k))
    (by positivity : 0≤(k.factorial:ℝ))
  unfold L1
  exact h.trans (hh.trans hh')

theorem L1_caps (hn : HermiteNorm) :
    L1 21/32+3*L1 19/8+3*L1 17/8 ≤ 920000000000 := by
  have ha := L1_sq_bound hn 21
  have hb := L1_sq_bound hn 19
  have hc := L1_sq_bound hn 17
  norm_num [Nat.factorial] at ha hb hc
  have h1 : L1 21 ≤ 22000000000000 := by nlinarith only [ha, sq_nonneg (L1 21-22000000000000)]
  have h2 : L1 19 ≤ 600000000000 := by nlinarith only [hb, sq_nonneg (L1 19-600000000000)]
  have h3 : L1 17 ≤ 20000000000 := by nlinarith only [hc, sq_nonneg (L1 17-20000000000)]
  linarith

theorem hd16_L1_bound (hn : HermiteNorm) : (∫ x in U, |hd 16 x|)≤920000000000 := by
  let a := fun x : ℝ=>|H 21 x| *Real.exp (-(x^2))
  let b := fun x : ℝ=>|H 19 x| *Real.exp (-(x^2))
  let c := fun x : ℝ=>|H 17 x| *Real.exp (-(x^2))
  have hi : IntegrableOn (fun x=>|hd 16 x|) U := (hd_integrable 16).abs.integrableOn
  have ha : IntegrableOn a U := (H_abs_integrable 21).integrableOn
  have hb : IntegrableOn b U := (H_abs_integrable 19).integrableOn
  have hc : IntegrableOn c U := (H_abs_integrable 17).integrableOn
  have hsum : IntegrableOn (fun x=>(1/32:ℝ)*a x+(3/8)*b x+(3/8)*c x) U :=
    ((ha.const_mul _).add (hb.const_mul _)).add (hc.const_mul _)
  have hp (x : ℝ) : |hd 16 x|≤(1/32:ℝ)*a x+(3/8)*b x+(3/8)*c x := by
    rw [hd16_split,abs_mul,abs_of_pos (Real.exp_pos _)]
    have hh := (abs_add_le (H 21 x/32+3*H 19 x/8) (3*H 17 x/8)).trans
      (add_le_add_left (abs_add_le (H 21 x/32) (3*H 19 x/8)) _)
    rw [abs_div,abs_div,abs_div,abs_mul,abs_mul] at hh
    norm_num at hh
    have hh' := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-(x^2))).le
    unfold a b c
    nlinarith
  have hh := integral_mono hi hsum hp
  have hsum_eq : (∫ x in U, (1/32:ℝ)*a x+(3/8)*b x+(3/8)*c x) =
      (1/32:ℝ)*L1 21+(3/8)*L1 19+(3/8)*L1 17 := by
    have h1 := ha.const_mul (1/32:ℝ)
    have h2 := hb.const_mul (3/8:ℝ)
    have h3 := hc.const_mul (3/8:ℝ)
    calc
      _ = (∫ x in U, (1/32:ℝ)*a x+(3/8)*b x)+(∫ x in U, (3/8:ℝ)*c x) := integral_add (h1.add h2) h3
      _ = ((∫ x in U, (1/32:ℝ)*a x)+(∫ x in U, (3/8:ℝ)*b x))+(∫ x in U, (3/8:ℝ)*c x) :=
        congrArg (fun y=>y+(∫ x in U, (3/8:ℝ)*c x)) (integral_add h1 h2)
      _ = _ := by
        rw [integral_const_mul,integral_const_mul,integral_const_mul]
        rfl
  change (∫ x in U, |hd 16 x|)≤∫ x in U, (1/32:ℝ)*a x+(3/8)*b x+(3/8)*c x at hh
  rw [hsum_eq] at hh
  change (∫ x in U, |hd 16 x|)≤(1/32:ℝ)*L1 21+(3/8)*L1 19+(3/8)*L1 17 at hh
  exact hh.trans (by linarith [L1_caps hn])

end
end ST

