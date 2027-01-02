import Mean
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
namespace Qi
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable def qiG (x y t : ℝ) : ℝ :=
  if t=0 then Real.log y - Real.log x else (y^t-x^t)/t
noncomputable def polyN (g : ℝ→ℝ) (t : ℝ) :=
  g t^2 * iteratedDeriv 3 g t - 3*g t*iteratedDeriv 1 g t*iteratedDeriv 2 g t +
    2*(iteratedDeriv 1 g t)^3
/-- Qi (1999), PDF p.7, Corollary 3, (2.31), with g defined in (1.5). -/
def QiUniformSign : Prop :=
  ∀ x y : ℝ, 0<x → x<y →
    (∀ t≥0, polyN (qiG x y) t ≤ 0) ∧ (∀ t≤0, 0 ≤ polyN (qiG x y) t)
noncomputable def intervalLaw (a b : ℝ) : Measure ℝ := volume.restrict (Ioc a b)
instance (a b : ℝ) : IsFiniteMeasure (intervalLaw a b) := by unfold intervalLaw; infer_instance
lemma interval_law_mass {a b : ℝ} (hab : a<b) : (intervalLaw a b).real univ = b-a := by
  rw [Measure.real,intervalLaw,Measure.restrict_apply_univ,Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
lemma interval_law_ne {a b : ℝ} (hab : a<b) : intervalLaw a b ≠ 0 := by
  intro h; have H:=interval_law_mass hab; rw [h] at H; simp at H; linarith
lemma affine_full (a b A B : ℝ) : Full (fun u:ℝ=>A+B*u) (intervalLaw a b) := by
  apply bounded_full (B:=|A| + |B| * max |a| |b|) (by fun_prop)
  unfold intervalLaw
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun u hu => ?_
  have hu' : |u| ≤ max |a| |b| := by
    apply abs_le.mpr
    constructor
    · have h := le_max_left |a| |b|
      have ha := neg_abs_le a
      linarith [hu.1]
    · have h := le_max_right |a| |b|
      linarith [le_abs_self b,hu.2]
  calc |A+B*u| ≤ |A| + |B*u| := abs_add_le _ _
    _ = |A| + |B| * |u| := by rw [abs_mul]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hu' (abs_nonneg _)) _
lemma affine_mom {a b A B t : ℝ} (hab : a<b) (hb : B≠0) (ht : t≠0) :
    mom (fun u:ℝ=>A+B*u) (intervalLaw a b) 0 t =
    (Real.exp (t*(A+B*b))-Real.exp (t*(A+B*a)))/(t*B) := by
  unfold mom intervalLaw
  simp only [pow_zero,one_mul]
  rw [← intervalIntegral.integral_of_le hab.le]
  let F := fun u:ℝ => Real.exp (t*(A+B*u))/(t*B)
  have D (u:ℝ) : HasDerivAt F (Real.exp (t*(A+B*u))) u := by
    have H := ((((hasDerivAt_id' u).const_mul B).const_add A).const_mul t).exp.div_const (t*B)
    have E : Real.exp (t*(A+B*u))*(t*B)/(t*B)=Real.exp (t*(A+B*u)) := by
      exact mul_div_cancel_right₀ _ (mul_ne_zero ht hb)
    simp only [mul_one] at H
    change HasDerivAt F (Real.exp (t*(A+B*u))*(t*B)/(t*B)) u at H
    rwa [E] at H
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>D u)
    ((by fun_prop : Continuous (fun u:ℝ=>Real.exp (t*(A+B*u)))).intervalIntegrable a b)
  rw [H]
  unfold F; ring
lemma affine_g {a b A B : ℝ} (hab : a<b) (hb : B≠0) :
    let x := Real.exp (min (A+B*a) (A+B*b))
    let y := Real.exp (max (A+B*a) (A+B*b))
    0<x ∧ x<y ∧ qiG x y = fun t => |B| * mom (fun u:ℝ=>A+B*u) (intervalLaw a b) 0 t := by
  by_cases hp : 0 < B
  · have hlt : A+B*a < A+B*b := by linarith [mul_lt_mul_of_pos_left hab hp]
    simp only [min_eq_left hlt.le,max_eq_right hlt.le,abs_of_pos hp,Real.exp_pos,Real.exp_lt_exp]
    refine ⟨trivial,hlt,?_⟩
    funext t
    by_cases ht : t=0
    · subst t
      rw [qiG,if_pos rfl,Real.log_exp,Real.log_exp,mom_at0]
      simp only [pow_zero,integral_const,interval_law_mass hab,smul_eq_mul,mul_one]
      ring
    · rw [qiG,if_neg ht,affine_mom hab hb ht,Real.rpow_def_of_pos (Real.exp_pos _),
        Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,Real.log_exp]
      rw [show (A+B*b)*t=t*(A+B*b) by ring,show (A+B*a)*t=t*(A+B*a) by ring]
      field_simp [hb,ht]
      <;> ring
  · have hn : B<0 := lt_of_le_of_ne (le_of_not_gt hp) hb
    have hlt : A+B*b < A+B*a := by linarith [mul_lt_mul_of_neg_left hab hn]
    simp only [min_eq_right hlt.le,max_eq_left hlt.le,abs_of_neg hn,Real.exp_pos,Real.exp_lt_exp]
    refine ⟨trivial,hlt,?_⟩
    funext t
    by_cases ht : t=0
    · subst t
      rw [qiG,if_pos rfl,Real.log_exp,Real.log_exp,mom_at0]
      simp only [pow_zero,integral_const,interval_law_mass hab,smul_eq_mul,mul_one]
      ring
    · rw [qiG,if_neg ht,affine_mom hab hb ht,Real.rpow_def_of_pos (Real.exp_pos _),
        Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,Real.log_exp]
      rw [show (A+B*b)*t=t*(A+B*b) by ring,show (A+B*a)*t=t*(A+B*a) by ring]
      field_simp [hb,ht]
      <;> ring
variable {Ω : Type*} [MeasurableSpace Ω] {z : Ω→ℝ} {μ : Measure Ω}
lemma scaled_derivs (hf : Full z μ) (k : ℕ) (c : ℝ) :
    iteratedDeriv k (fun t => c*mom z μ 0 t) = fun t=>c*mom z μ k t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    funext t; exact ((momD hf k t).const_mul c).deriv
lemma scaled_N (hf : Full z μ) (hn : μ ≠ 0) (c t : ℝ) :
    polyN (fun u => c*mom z μ 0 u) t = (c*mom z μ 0 t)^3 * skew z μ t := by
  have hp := (mom_pos hf hn t).ne'
  unfold polyN skew rat
  rw [scaled_derivs hf 3 c,scaled_derivs hf 1 c,scaled_derivs hf 2 c]
  simp only
  field_simp [hp]
  <;> ring
lemma constant_skew (A : ℝ) (a b : ℝ) (hab : a<b) (t : ℝ) :
    skew (fun _ : ℝ=>A) (intervalLaw a b) t = 0 := by
  have hf := affine_full a b A 0
  have hn := interval_law_ne hab
  have H (k : ℕ) : rat (fun _ : ℝ=>A) (intervalLaw a b) k t = A^k := by
    unfold rat mom
    rw [integral_const,integral_const]
    simp only [smul_eq_mul,pow_zero,one_mul,interval_law_mass hab]
    field_simp [ne_of_gt (sub_pos.mpr hab),Real.exp_ne_zero]
    <;> ring
  simp only [skew,H]
  ring
theorem affine_signs (qi : QiUniformSign) {a b : ℝ} (hab : a<b) (A B : ℝ) :
    (∀ t>0, skew (fun u:ℝ=>A+B*u) (intervalLaw a b) t ≤ 0) ∧
    (∀ t<0, 0 ≤ skew (fun u:ℝ=>A+B*u) (intervalLaw a b) t) := by
  by_cases hb:B=0
  · subst B
    simpa [constant_skew A a b hab]
  have hf := affine_full a b A B
  have hm := interval_law_ne hab
  obtain ⟨hx,hxy,hg⟩ := affine_g (A:=A) hab hb
  obtain ⟨hpos,hneg⟩ := qi _ _ hx hxy
  have cpos : 0 < |B| := abs_pos.mpr hb
  constructor
  · intro t ht
    have H := hpos t ht.le
    rw [hg,scaled_N hf hm] at H
    exact nonpos_of_mul_nonpos_right H (pow_pos (mul_pos cpos (mom_pos hf hm t)) _)
  · intro t ht
    have H := hneg t ht.le
    rw [hg,scaled_N hf hm] at H
    exact nonneg_of_mul_nonneg_right H (pow_pos (mul_pos cpos (mom_pos hf hm t)) _)
end Qi
