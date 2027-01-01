import Scalar
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
open Set Finset Filter MeasureTheory
noncomputable section
namespace RS
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
abbrev RV (Ω : Type*) := Ω→ℝ
def ex (μ : Measure Ω) (f : RV Ω) : ℝ := ∫ w,f w ∂μ
def sumRV (n : ℕ) (D : ℕ→RV Ω) : RV Ω := fun w=>sumN n (fun i=>D i w)
def avgRV (n : ℕ) (D : ℕ→RV Ω) : RV Ω := fun w=>avgN n (fun i=>D i w)
def scRV (n : ℕ) (D : ℕ→RV Ω) : RV Ω := fun w=>scN n (fun i=>D i w)
def SqInt (μ : Measure Ω) (f : RV Ω) : Prop := Measurable f ∧ Integrable (fun w=>f w^2) μ
def sqMom (μ : Measure Ω) (f : RV Ω) := ex μ (fun w=>f w^2)

theorem ex_const [IsProbabilityMeasure μ] (c : ℝ) : ex μ (fun _=>c)=c := by simp [ex]
theorem ex_add {f g : RV Ω} (hf : Integrable f μ) (hg : Integrable g μ) :
    ex μ (fun w=>f w+g w)=ex μ f+ex μ g := integral_add hf hg
theorem ex_sub {f g : RV Ω} (hf : Integrable f μ) (hg : Integrable g μ) :
    ex μ (fun w=>f w-g w)=ex μ f-ex μ g := integral_sub hf hg
theorem ex_scale (c : ℝ) (f : RV Ω) : ex μ (fun w=>c*f w)=c*ex μ f := integral_const_mul c f
theorem ex_congr {f g : RV Ω} (h : f=ᵐ[μ]g) : ex μ f=ex μ g := integral_congr_ae h
theorem ex_nonneg {f : RV Ω} (h : ∀ᵐ w ∂μ,0≤f w) : 0≤ex μ f := integral_nonneg_of_ae h
theorem ex_mono {f g : RV Ω} (hf : Integrable f μ) (hg : Integrable g μ) (h : ∀ᵐ w ∂μ,f w≤g w) :
    ex μ f≤ex μ g := integral_mono_ae hf hg h
theorem ex_sum {ι : Type*} (s : Finset ι) (D : ι→RV Ω) (h : ∀ i∈s,Integrable (D i) μ) :
    ex μ (fun w=>∑ i∈s,D i w)=∑ i∈s,ex μ (D i) := by
  simpa only [ex,Finset.sum_apply] using (integral_finsetSum s h)

theorem integrable_bounded [IsFiniteMeasure μ] {f : RV Ω} {B : ℝ}
    (hf : Measurable f) (hB : ∀ᵐ w ∂μ,|f w|≤B) : Integrable f μ :=
  (integrable_const B).mono' hf.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hB)

theorem sqMom_nonneg (μ : Measure Ω) (f : RV Ω) : 0≤sqMom μ f :=
  ex_nonneg (Eventually.of_forall fun _=>sq_nonneg _)
theorem sqInt_integrable [IsFiniteMeasure μ] {f : RV Ω} (hf : SqInt μ f) : Integrable f μ := by
  apply ((integrable_const (1:ℝ)).add hf.2).mono' hf.1.aestronglyMeasurable
  filter_upwards with w
  rw [Real.norm_eq_abs]
  have h := sq_nonneg (|f w|-1)
  change |f w|≤1+f w^2
  nlinarith [sq_abs (f w)]

theorem sqInt_bounded [IsFiniteMeasure μ] {f : RV Ω} {B : ℝ}
    (hf : Measurable f) (hB0 : 0≤B) (hB : ∀ᵐ w ∂μ,|f w|≤B) : SqInt μ f := by
  refine ⟨hf,integrable_bounded (B:=B^2) (hf.pow_const 2) ?_⟩
  filter_upwards [hB] with w hw
  rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hw 2

theorem sqInt_const [IsFiniteMeasure μ] (c : ℝ) : SqInt μ (fun _=>c) :=
  ⟨measurable_const,integrable_const _⟩

theorem sqInt_abs {f : RV Ω} (hf : SqInt μ f) : SqInt μ (fun w=>|f w|) := by
  refine ⟨by simpa only [Real.norm_eq_abs] using hf.1.norm,?_⟩
  simpa only [sq_abs] using hf.2

theorem sqInt_add {f g : RV Ω} (hf : SqInt μ f) (hg : SqInt μ g) :
    SqInt μ (fun w=>f w+g w) := by
  refine ⟨hf.1.add hg.1,?_⟩
  apply ((hf.2.add hg.2).const_mul 2).mono' ((hf.1.add hg.1).pow_const 2).aestronglyMeasurable
  filter_upwards with w
  change |(f w+g w)^2|≤2*(f w^2+g w^2)
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (f w-g w)]

theorem sqInt_scale (c : ℝ) {f : RV Ω} (hf : SqInt μ f) : SqInt μ (fun w=>c*f w) := by
  refine ⟨measurable_const.mul hf.1,?_⟩
  simpa only [mul_pow] using hf.2.const_mul (c^2)
theorem sqInt_sub {f g : RV Ω} (hf : SqInt μ f) (hg : SqInt μ g) :
    SqInt μ (fun w=>f w-g w) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using sqInt_add hf (sqInt_scale (-1) hg)
theorem sqInt_prod {f g : RV Ω} (hf : SqInt μ f) (hg : SqInt μ g) :
    Integrable (fun w=>f w*g w) μ := by
  apply (hf.2.add hg.2).mono' (hf.1.mul hg.1).aestronglyMeasurable
  filter_upwards with w
  change |f w*g w|≤f w^2+g w^2
  rw [abs_mul,←sq_abs (f w),←sq_abs (g w)]
  nlinarith [sq_nonneg (|f w|-|g w|),abs_nonneg (f w),abs_nonneg (g w),mul_nonneg (abs_nonneg (f w)) (abs_nonneg (g w))]

theorem sqMom_abs {f : RV Ω} : sqMom μ (fun w=>|f w|)=sqMom μ f := by simp [sqMom,ex,sq_abs]
theorem sqMom_scale (c : ℝ) (f : RV Ω) : sqMom μ (fun w=>c*f w)=c^2*sqMom μ f := by
  simp only [sqMom,mul_pow,ex_scale]
theorem sqMom_add {f g : RV Ω} (hf : SqInt μ f) (hg : SqInt μ g) :
    sqMom μ (fun w=>f w+g w)=sqMom μ f+2*ex μ (fun w=>f w*g w)+sqMom μ g := by
  unfold sqMom
  rw [show (fun w=>(f w+g w)^2)=(fun w=>(f w^2+2*(f w*g w))+g w^2) by funext w; ring,
    ex_add (f:=fun w=>f w^2+2*(f w*g w)) (hf.2.add ((sqInt_prod hf hg).const_mul 2)) hg.2,
    ex_add (f:=fun w=>f w^2) (g:=fun w=>2*(f w*g w)) hf.2 ((sqInt_prod hf hg).const_mul 2),ex_scale]

theorem sumRV_succ (n : ℕ) (D : ℕ→RV Ω) :
    sumRV (n+1) D=(fun w=>sumRV n D w+D n w) := by funext w; exact sumN_succ _ _
theorem sumRV_sub (n : ℕ) (D E : ℕ→RV Ω) :
    sumRV n (fun i w=>D i w-E i w)=(fun w=>sumRV n D w-sumRV n E w) := by
  funext w; exact sumN_sub _ _ _
theorem sumRV_const (n : ℕ) (c : ℝ) : sumRV (Ω:=Ω) n (fun _ _=>c)=(fun _=>n*c) := by funext w; exact sumN_const _ _
theorem sumRV_meas {D : ℕ→RV Ω} (hD : ∀ i, Measurable (D i)) (n : ℕ) : Measurable (sumRV n D) :=
  Finset.measurable_sum (range n) (fun i _=>hD i)
theorem sumRV_int {D : ℕ→RV Ω} (hD : ∀ i, Integrable (D i) μ) (n : ℕ) : Integrable (sumRV n D) μ := by
  change Integrable (fun w=>∑ i∈range n,D i w) μ
  exact integrable_finsetSum (range n) (fun i _=>hD i)
theorem sumRV_sqInt [IsFiniteMeasure μ] {D : ℕ→RV Ω} (hD : ∀ i,SqInt μ (D i)) (n : ℕ) :
    SqInt μ (sumRV n D) := by
  induction n with
  | zero =>
    rw [show sumRV 0 D=(fun _=>0) by funext w; simp [sumRV,sumN]]
    exact sqInt_const 0
  | succ n ih => rw [sumRV_succ]; exact sqInt_add ih (hD n)

theorem scRV_eq (n : ℕ) (D : ℕ→RV Ω) : scRV n D=fun w=>(Real.sqrt n)⁻¹*sumRV n D w := by
  funext w; simp [scRV,scN,sumRV,div_eq_mul_inv,mul_comm]
theorem avgRV_eq (n : ℕ) (D : ℕ→RV Ω) : avgRV n D=fun w=>(n:ℝ)⁻¹*sumRV n D w := by
  funext w; simp [avgRV,avgN,sumRV,div_eq_mul_inv,mul_comm]
theorem sqInt_scRV [IsFiniteMeasure μ] {D : ℕ→RV Ω} (hD : ∀ i,SqInt μ (D i)) (n : ℕ) :
    SqInt μ (scRV n D) := by rw [scRV_eq]; exact sqInt_scale _ (sumRV_sqInt hD n)
theorem sqInt_avgRV [IsFiniteMeasure μ] {D : ℕ→RV Ω} (hD : ∀ i,SqInt μ (D i)) (n : ℕ) :
    SqInt μ (avgRV n D) := by rw [avgRV_eq]; exact sqInt_scale _ (sumRV_sqInt hD n)

-- Cauchy-Schwarz, proved by integrating a square (including zero moment).
theorem cs_abs {f g : RV Ω} (hf : SqInt μ f) (hg : SqInt μ g) :
    ex μ (fun w=>|f w| * |g w|)≤Real.sqrt (sqMom μ f)*Real.sqrt (sqMom μ g) := by
  let A := sqMom μ f
  let B := sqMom μ g
  let C := ex μ (fun w=>|f w| * |g w|)
  have hA : 0≤A := sqMom_nonneg _ _
  have hB : 0≤B := sqMom_nonneg _ _
  have hC : 0≤C := ex_nonneg (Eventually.of_forall fun w=>mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hi := sqInt_prod (sqInt_abs hf) (sqInt_abs hg)
  have bound (t : ℝ) : 2*t*C≤A+t^2*B := by
    have H := ex_mono ((hi.const_mul (2*t))) (hf.2.add (hg.2.const_mul (t^2)))
      (Eventually.of_forall (fun w=>by
        change 2*t*(|f w| * |g w|)≤f w^2+t^2*g w^2
        nlinarith [sq_nonneg (|f w|-t*|g w|),sq_abs (f w),congrArg (fun z:ℝ=>t^2*z) (sq_abs (g w))]))
    change ex μ (fun w=>2*t*(|f w| * |g w|))≤ex μ (fun w=>f w^2+t^2*g w^2) at H
    rw [ex_scale,ex_add hf.2 (hg.2.const_mul (t^2)),ex_scale] at H
    exact H
  have HC : C^2≤A*B := by
    rcases hB.eq_or_lt with hz|hp
    · have hC0 : C=0 := by
        by_contra hn
        have hcp : 0<C := lt_of_le_of_ne hC (Ne.symm hn)
        have H := bound ((A+1)/(2*C))
        rw [←hz,mul_zero,add_zero] at H
        have E : 2*((A+1)/(2*C))*C=A+1 := by field_simp <;> ring
        rw [E] at H; linarith
      rw [hC0,←hz]; simp
    · have H := bound (C/B)
      have H' := mul_le_mul_of_nonneg_right H hp.le
      field_simp [hp.ne'] at H'
      nlinarith
  change C≤Real.sqrt A*Real.sqrt B
  have H := mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)
  have H' : (Real.sqrt A*Real.sqrt B)^2=A*B := by rw [mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hB]
  nlinarith

end RS
