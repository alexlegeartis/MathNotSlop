import Scalar
import Mathlib.MeasureTheory.Integral.Prod
namespace RRRZ
noncomputable section
open MeasureTheory Set Filter
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
structure Rank (α : Type*) [MeasurableSpace α] where
  r : α → ℝ
  meas : Measurable r
  nonneg : ∀ x, 0 ≤ r x
  leone : ∀ x, r x ≤ 1

variable (R : Rank α) (S : Rank β)
variable (μ : Measure α) [IsProbabilityMeasure μ]
variable (ν : Measure β) [IsProbabilityMeasure ν]

lemma bint {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} [IsFiniteMeasure m]
    {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ x, |f x| ≤ C) :
    Integrable f m := Integrable.of_bound hf.aestronglyMeasurable C
      (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using h x))
lemma wint (n : ℕ) : Integrable (fun x => w n (R.r x)) μ := by
  apply bint (by unfold w; exact (measurable_const.sub R.meas).pow_const _) (C := 1)
  intro x; rw [abs_of_nonneg (w_nonneg _ (R.leone x))]
  exact w_le_one _ (R.nonneg x) (R.leone x)
lemma vint (n : ℕ) : Integrable (fun x => v n (R.r x)) μ := by
  apply bint (by unfold v w; exact R.meas.mul ((measurable_const.sub R.meas).pow_const _)) (C := 1)
  intro x
  unfold v
  rw [abs_of_nonneg (mul_nonneg (R.nonneg x) (w_nonneg _ (R.leone x)))]
  exact mul_le_one₀ (R.leone x) (w_nonneg _ (R.leone x)) (w_le_one _ (R.nonneg x) (R.leone x))
lemma tailint (n : ℕ) (δ : ℝ) : Integrable (fun x => tail n δ (R.r x)) μ := by
  apply bint (C := 1)
  · unfold tail w
    exact Measurable.ite (measurableSet_lt measurable_const R.meas) (by exact (measurable_const.sub R.meas).pow_const _) measurable_const
  · intro x; unfold tail; split_ifs
    · rw [abs_of_nonneg (w_nonneg _ (R.leone x))]
      exact w_le_one _ (R.nonneg x) (R.leone x)
    · norm_num

def moment (n : ℕ) := (n:ℝ) * ∫ x, w n (R.r x) ∂μ
def Mv (n : ℕ) := (n:ℝ) * ∫ x, v n (R.r x) ∂μ
def Mt (n : ℕ) (δ : ℝ) := (n:ℝ) * ∫ x, tail n δ (R.r x) ∂μ
def MomentBound := ∀ n : ℕ, moment R μ n ≤ 1
lemma moment_nonneg (n : ℕ) : 0 ≤ moment R μ n :=
  mul_nonneg (Nat.cast_nonneg _) (integral_nonneg (fun x => w_nonneg _ (R.leone x)))
lemma Mv_nonneg (n : ℕ) : 0 ≤ Mv R μ n :=
  mul_nonneg (Nat.cast_nonneg _) (integral_nonneg (fun x => mul_nonneg (R.nonneg x) (w_nonneg _ (R.leone x))))
lemma Mt_nonneg (n : ℕ) (δ : ℝ) : 0 ≤ Mt R μ n δ := by
  change 0 ≤ (n:ℝ) * (∫ x, tail n δ (R.r x) ∂μ)
  refine mul_nonneg (Nat.cast_nonneg n) (integral_nonneg (f := fun x => tail n δ (R.r x)) ?_)
  intro x; change 0 ≤ tail n δ (R.r x); unfold tail; split_ifs
  · exact w_nonneg _ (R.leone x)
  · rfl

lemma Mv_bound (h : MomentBound R μ) {n : ℕ} (hn : 2 ≤ n) : Mv R μ n ≤ 6/(n:ℝ) := by
  obtain ⟨hm,hmn,hnm,hk⟩ := half_bounds hn
  have hn0 : 0 < (n:ℝ) := by positivity
  have hm0 : 0 < ((n/2:ℕ):ℝ) := by exact_mod_cast (show 0<n/2 by omega)
  have HI := integral_mono (vint R μ n) ((wint R μ (n/2)).const_mul (2/(n:ℝ))) (fun x => v_bound hn (R.nonneg x) (R.leone x))
  rw [integral_const_mul] at HI
  have H := h (n/2); unfold moment at H
  have J := integral_nonneg (μ := μ) (f := fun x => w (n/2) (R.r x)) (fun x => w_nonneg (n/2) (R.leone x))
  unfold Mv
  apply (mul_le_mul_of_nonneg_left HI hn0.le).trans
  rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hn0)]
  apply (le_div_iff₀ hn0).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hnm) J]

lemma Mt_bound (h : MomentBound R μ) {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hd : 0 ≤ δ) :
    Mt R μ n δ ≤ 3*Real.exp (-(n:ℝ)*δ/2) := by
  obtain ⟨hm,hmn,hnm,hk⟩ := half_bounds hn
  have hn0 : 0 < (n:ℝ) := by positivity
  let e := Real.exp (-(n:ℝ)*δ/2)
  have HI := integral_mono (tailint R μ n δ) ((wint R μ (n/2)).const_mul e)
    (fun x => tail_bound hn (R.nonneg x) (R.leone x) hd)
  rw [integral_const_mul] at HI
  have H := h (n/2); unfold moment at H
  have J := integral_nonneg (μ := μ) (f := fun x => w (n/2) (R.r x)) (fun x => w_nonneg (n/2) (R.leone x))
  unfold Mt
  apply (mul_le_mul_of_nonneg_left HI hn0.le).trans
  have K : (n:ℝ)*(∫ x, w (n/2) (R.r x) ∂μ) ≤ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hnm) J]
  calc
    _ = e*((n:ℝ)*(∫ x, w (n/2) (R.r x) ∂μ)) := by ring
    _ ≤ _ := by dsimp [e]; nlinarith [mul_le_mul_of_nonneg_left K (Real.exp_nonneg (-(n:ℝ)*δ/2))]

lemma wmeas (n : ℕ) : Measurable (fun x => w n (R.r x)) := by unfold w; exact (measurable_const.sub R.meas).pow_const _
lemma vmeas (n : ℕ) : Measurable (fun x => v n (R.r x)) := by unfold v w; exact R.meas.mul ((measurable_const.sub R.meas).pow_const _)
lemma tmeas (n : ℕ) (δ : ℝ) : Measurable (fun x => tail n δ (R.r x)) := by
  unfold tail
  exact Measurable.ite (measurableSet_lt measurable_const R.meas) (wmeas R n) measurable_const
lemma pairint (n : ℕ) {δ : ℝ} (hδ : δ ≤ 1/4) :
    Integrable (fun z : α × β => pair n δ (R.r z.1) (S.r z.2)) (μ.prod ν) := by
  apply bint (C := 1)
  · unfold pair
    apply Measurable.ite
    · exact (measurableSet_le (R.meas.comp measurable_fst) measurable_const).inter
        (measurableSet_le (S.meas.comp measurable_snd) measurable_const)
    · exact ((measurable_const.sub (R.meas.comp measurable_fst)).sub (S.meas.comp measurable_snd)).pow_const _
    · exact measurable_const
  · intro z; unfold pair; split_ifs with h
    · have h0 : 0 ≤ 1-R.r z.1-S.r z.2 := by linarith [h.1,h.2]
      have h1 : 1-R.r z.1-S.r z.2 ≤ 1 := by linarith [R.nonneg z.1,S.nonneg z.2]
      rw [abs_of_nonneg (pow_nonneg h0 _)]
      exact pow_le_one₀ h0 h1
    · norm_num

lemma pair_moment_lower {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : δ ≤ 1/4) :
    moment R μ n * moment S ν n - Mt R μ n δ * moment S ν n -
      moment R μ n * Mt S ν n δ - 2*(n:ℝ)*Mv R μ n*Mv S ν n ≤
      (n:ℝ)^2 * ∫ z : α × β, pair n δ (R.r z.1) (S.r z.2) ∂(μ.prod ν) := by
  let A := fun z : α × β => w n (R.r z.1)*w n (S.r z.2)
  let B := fun z : α × β => tail n δ (R.r z.1)*w n (S.r z.2)
  let C := fun z : α × β => w n (R.r z.1)*tail n δ (S.r z.2)
  let E := fun z : α × β => v n (R.r z.1)*v n (S.r z.2)
  have iA : Integrable A (μ.prod ν) := (wint R μ n).mul_prod (wint S ν n)
  have iB : Integrable B (μ.prod ν) := (tailint R μ n δ).mul_prod (wint S ν n)
  have iC : Integrable C (μ.prod ν) := (wint R μ n).mul_prod (tailint S ν n δ)
  have iE : Integrable E (μ.prod ν) := (vint R μ n).mul_prod (vint S ν n)
  have I := integral_mono (((iA.sub iB).sub iC).sub (iE.const_mul (2*(n:ℝ)))) (pairint R S μ ν n hδ)
    (fun z => by
      dsimp [A,B,C,E]
      simpa only [mul_assoc] using pair_bound hn (R.nonneg z.1) (R.leone z.1) (S.nonneg z.2) (S.leone z.2) hδ)
  have eq1 : (∫ x, A x-B x-C x-2*(n:ℝ)*E x ∂(μ.prod ν)) =
      (∫ x, A x-B x-C x ∂(μ.prod ν)) - (∫ x, 2*(n:ℝ)*E x ∂(μ.prod ν)) := by
    exact integral_sub ((iA.sub iB).sub iC) (iE.const_mul (2*(n:ℝ)))
  have eq2 : (∫ x, A x-B x-C x ∂(μ.prod ν)) =
      (∫ x, A x-B x ∂(μ.prod ν)) - (∫ x, C x ∂(μ.prod ν)) := integral_sub (iA.sub iB) iC
  change (∫ x, A x-B x-C x-2*(n:ℝ)*E x ∂(μ.prod ν)) ≤ _ at I
  rw [eq1, eq2, integral_sub iA iB, integral_const_mul] at I
  dsimp [A,B,C,E] at I
  rw [integral_prod_mul (fun x => w n (R.r x)) (fun y => w n (S.r y)),
    integral_prod_mul (fun x => tail n δ (R.r x)) (fun y => w n (S.r y)),
    integral_prod_mul (fun x => w n (R.r x)) (fun y => tail n δ (S.r y)),
    integral_prod_mul (fun x => v n (R.r x)) (fun y => v n (S.r y))] at I
  unfold moment Mv Mt
  calc
    _ = (n:ℝ)^2 * ((∫ x, w n (R.r x) ∂μ) * (∫ y, w n (S.r y) ∂ν) -
      (∫ x, tail n δ (R.r x) ∂μ) * (∫ y, w n (S.r y) ∂ν) -
      (∫ x, w n (R.r x) ∂μ) * (∫ y, tail n δ (S.r y) ∂ν) -
      2*(n:ℝ)*((∫ x, v n (R.r x) ∂μ) * (∫ y, v n (S.r y) ∂ν))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left I (sq_nonneg (n:ℝ))

/-- Exact error estimate for the two independent rank laws. -/
theorem rank_joint_bound (hR : MomentBound R μ) (hS : MomentBound S ν)
    {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1/4) :
    moment R μ n * moment S ν n - 73/(n:ℝ) - 6*Real.exp (-(n:ℝ)*δ/2) ≤
      (n:ℝ)*((n:ℝ)-1) * ∫ z : α × β, pair n δ (R.r z.1) (S.r z.2) ∂(μ.prod ν) := by
  let a := moment R μ n; let b := moment S ν n
  let u := Mv R μ n; let v' := Mv S ν n
  let p := Mt R μ n δ; let q := Mt S ν n δ
  let e := Real.exp (-(n:ℝ)*δ/2)
  have hn0 : 0 < (n:ℝ) := by positivity
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have ha0 : 0 ≤ a := moment_nonneg R μ n
  have hb0 : 0 ≤ b := moment_nonneg S ν n
  have ha1 : a ≤ 1 := hR n
  have hb1 : b ≤ 1 := hS n
  have hu0 : 0 ≤ u := Mv_nonneg R μ n
  have hv0 : 0 ≤ v' := Mv_nonneg S ν n
  have hp0 : 0 ≤ p := Mt_nonneg R μ n δ
  have hq0 : 0 ≤ q := Mt_nonneg S ν n δ
  have hu : u ≤ 6/(n:ℝ) := Mv_bound R μ hR hn
  have hv : v' ≤ 6/(n:ℝ) := Mv_bound S ν hS hn
  have hp : p ≤ 3*e := Mt_bound R μ hR hn hd
  have hq : q ≤ 3*e := Mt_bound S ν hS hn hd
  have hpb : p*b ≤ 3*e := (mul_le_of_le_one_right hp0 hb1).trans hp
  have haq : a*q ≤ 3*e := (mul_le_of_le_one_left hq0 ha1).trans hq
  have hab : a*b ≤ 1 := mul_le_one₀ ha1 hb0 hb1
  have huv : u*v' ≤ (6/(n:ℝ))^2 := by
    rw [pow_two]
    exact mul_le_mul hu hv hv0 (by positivity)
  have herr : 2*(n:ℝ)*u*v' ≤ 72/(n:ℝ) := by
    calc
      _ = 2*(n:ℝ)*(u*v') := by ring
      _ ≤ 2*(n:ℝ)*(6/(n:ℝ))^2 := mul_le_mul_of_nonneg_left huv (by positivity)
      _ = _ := by field_simp <;> ring
  have H := pair_moment_lower R S μ ν hn hd'
  change a*b-p*b-a*q-2*(n:ℝ)*u*v' ≤ _ at H
  have H' : a*b - 72/(n:ℝ) - 6*e ≤ _ := (show a*b - 72/(n:ℝ)-6*e ≤ a*b-p*b-a*q-2*(n:ℝ)*u*v' by linarith).trans H
  let f := ((n:ℝ)-1)/(n:ℝ)
  have hf0 : 0 ≤ f := div_nonneg (by linarith) hn0.le
  have hf1 : f ≤ 1 := (div_le_one hn0).mpr (by linarith)
  have hfac := mul_le_mul_of_nonneg_left H' hf0
  have hmain : f*a*b ≥ a*b-1/(n:ℝ) := by
    have hab2 : a*b/(n:ℝ) ≤ 1/(n:ℝ) := div_le_div_of_nonneg_right hab hn0.le
    have heq : f*a*b = a*b-a*b/(n:ℝ) := by dsimp [f]; field_simp <;> ring
    linarith
  have hcost1 : f*(72/(n:ℝ)) ≤ 72/(n:ℝ) := mul_le_of_le_one_left (by positivity) hf1
  have hcost2 : f*(6*e) ≤ 6*e := mul_le_of_le_one_left (by dsimp [e]; positivity) hf1
  have hL : a*b-73/(n:ℝ)-6*e ≤ f*(a*b-72/(n:ℝ)-6*e) := by
    rw [mul_sub,mul_sub,←mul_assoc]
    have he : (73:ℝ)/(n:ℝ) = 72/(n:ℝ)+1/(n:ℝ) := by ring
    linarith
  apply hL.trans
  convert hfac using 1
  dsimp [f]; field_simp <;> ring
end
end RRRZ
#print axioms RRRZ.rank_joint_bound
