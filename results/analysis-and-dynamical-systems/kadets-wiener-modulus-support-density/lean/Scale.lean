import Attainment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open scoped ENNReal
open Set Filter Topology MeasureTheory
namespace KMW
noncomputable section

def charFun (μ : Measure ℝ) (t : ℝ) : ℂ := ∫ x, Complex.exp (Complex.I*(↑(t*x):ℂ)) ∂μ
/-- Fixed small-ratio Bernoulli Cantor probability, its lower (Ahlfors) mass
    and real-frequency Salem–Erdős decay. No angular scaling assumed. -/
def RealCantorInput : Prop := ∃ (L : ℝ),0<L ∧ ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧
  ∃ E : Set ℝ, IsCompact E ∧ E.Nonempty ∧ E⊆Icc (-1/2) (1/2) ∧
  (∀ᵐ x : ℝ ∂μ,x∈E) ∧
  (∀ x∈E,∀ r : ℝ,0<r → r≤1 → L*r^α≤μ.real {y | |y-x|≤r}) ∧
  Tendsto (charFun μ) atTop (𝓝 0)

/-- Map the real line to the circle by a small-angle parametrization. -/
def angular (δ x : ℝ) : ℂ := Complex.exp (Complex.I*(↑(δ*x):ℂ))
lemma angular_norm (δ x : ℝ) : ‖angular δ x‖=1 := Complex.norm_exp_I_mul_ofReal _
lemma angular_cont (δ : ℝ) : Continuous (angular δ) := by unfold angular; fun_prop
def angleCirc (δ x : ℝ) : Circ :=
  ⟨angular δ x,by rw [Metric.mem_sphere,dist_zero_right,angular_norm]⟩
lemma angleCirc_meas (δ : ℝ) : Measurable (angleCirc δ) := ((angular_cont δ).subtype_mk _).measurable
lemma angle_gap (δ x y : ℝ) (hδ : 0≤δ) : ‖angular δ x-angular δ y‖≤δ*|x-y| := by
  have he : angular δ x=angular δ y*Complex.exp (Complex.I*(↑(δ*(x-y)):ℂ)) := by
    unfold angular
    rw [←Complex.exp_add]
    push_cast; congr 1; ring
  rw [he,←mul_sub_one,norm_mul,angular_norm,one_mul,Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  calc
    _ ≤ 2*|δ*(x-y)/2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = _ := by rw [abs_div,abs_mul,abs_of_nonneg hδ,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]; ring
lemma angular_zero (δ : ℝ) : angular δ 0=1 := by simp [angular]
lemma angle_near (δ x : ℝ) (hδ : 0≤δ) (hx : x∈Icc (-1/2) (1/2)) :
    ‖angular δ x-1‖≤δ := by
  have H := angle_gap δ x 0 hδ
  rw [angular_zero,sub_zero] at H
  exact H.trans (by have h : |x|≤1 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩; nlinarith)

def angularMeasure (μ : Measure ℝ) (δ : ℝ) : Measure Circ := μ.map (angleCirc δ)
instance angleProb (μ : Measure ℝ) [IsProbabilityMeasure μ] (δ : ℝ) :
    IsProbabilityMeasure (angularMeasure μ δ) := μ.isProbabilityMeasure_map (angleCirc_meas δ).aemeasurable
lemma angle_moments (μ : Measure ℝ) [IsProbabilityMeasure μ] (δ : ℝ) (n : ℕ) :
    moments (angularMeasure μ δ) n=charFun μ ((n+1)*δ) := by
  unfold moments angularMeasure charFun
  rw [integral_map (angleCirc_meas δ).aemeasurable (f:=fun v : Circ => (v:ℂ)^(n+1)) ((continuous_subtype_val.pow _).aestronglyMeasurable)]
  apply integral_congr_ae
  filter_upwards with x
  change (angular δ x)^(n+1)=_
  unfold angular
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
lemma angle_raj (μ : Measure ℝ) [IsProbabilityMeasure μ] {δ : ℝ} (hδ : 0<δ)
    (h : Tendsto (charFun μ) atTop (𝓝 0)) : Rajchman (angularMeasure μ δ) := by
  unfold Rajchman
  change Tendsto (fun n=>moments (angularMeasure μ δ) n) atTop (𝓝 0)
  simp_rw [angle_moments]
  apply h.comp
  apply Filter.Tendsto.atTop_mul_const hδ
  simpa only [Nat.cast_add,Nat.cast_one,Function.comp_def] using (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
lemma angle_support (μ : Measure ℝ) [IsProbabilityMeasure μ] (δ : ℝ) {E : Set ℝ}
    (hE : IsCompact E) (h : ∀ᵐ x : ℝ ∂μ,x∈E) :
    ∀ᵐ v : Circ ∂angularMeasure μ δ,(v:ℂ)∈angular δ '' E := by
  unfold angularMeasure
  apply (ae_map_iff (angleCirc_meas δ).aemeasurable ((hE.image (angular_cont δ)).isClosed.measurableSet.preimage continuous_subtype_val.measurable)).mpr
  filter_upwards [h] with x hx
  exact ⟨x,hx,rfl⟩

lemma angle_lower (μ : Measure ℝ) [IsProbabilityMeasure μ] (δ L : ℝ) (hδ : 0<δ) (hL : 0<L)
    {E : Set ℝ} (h : ∀ x∈E,∀ r : ℝ,0<r → r≤1 → L*r^α≤μ.real {y | |y-x|≤r})
    {z : ℂ} (hz : z∈angular δ '' E) {r : ℝ} (hr : 0<r) (hr' : r≤4*δ) :
    (L/(4:ℝ)^α)*(r/δ)^α≤(angularMeasure μ δ).real {v : Circ|‖(v:ℂ)-z‖≤r} := by
  obtain ⟨x,hx,rfl⟩ := hz
  let s := r/(4*δ)
  have hs : 0<s := by positivity
  have hs1 : s≤1 := (div_le_one (by positivity)).mpr hr'
  have H := h x hx s hs hs1
  let P : Set Circ := {v | ‖(v:ℂ)-angular δ x‖≤r}
  have hP : MeasurableSet P := (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).measurableSet
  have hsub : {y : ℝ | |y-x|≤s} ⊆ (angleCirc δ) ⁻¹' P := by
    intro y hy
    change ‖angular δ y-angular δ x‖≤r
    have H := (angle_gap δ y x hδ.le).trans (mul_le_mul_of_nonneg_left hy hδ.le)
    have he : δ*s=r/4 := by dsimp [s]; field_simp [hδ.ne']
    rw [he] at H
    linarith
  have HM := measureReal_mono (μ:=μ) hsub
  have he : (L/(4:ℝ)^α)*(r/δ)^α=L*s^α := by
    dsimp [s]
    have heq : r/(4*δ)=(r/δ)/4 := by field_simp [hδ.ne']
    rw [heq,Real.div_rpow (div_nonneg hr.le hδ.le) (by norm_num : (0:ℝ)≤4)]
    ring
  rw [he]
  change L*s^α≤(angularMeasure μ δ).real P
  unfold Measure.real angularMeasure
  rw [Measure.map_apply (angleCirc_meas δ) hP]
  exact H.trans HM

theorem canton_scale (prior : RealCantorInput) : CantorInput := by
  obtain ⟨L,hL,μ,hμ,E,hE,hNE,hsmall,hSupport,hLower,hRaj⟩ := prior
  letI : IsProbabilityMeasure μ := hμ
  refine ⟨L/(4:ℝ)^α,by positivity,?_⟩
  intro δ hδ hδ10
  refine ⟨{ μ := angularMeasure μ δ
            prob := angleProb μ δ
            E := angular δ '' E
            compact := hE.image (angular_cont δ)
            nonempty := hNE.image _
            sphere := ?_
            near := ?_
            support := angle_support μ δ hE hSupport
            lower := ?_
            raj := angle_raj μ hδ hRaj }⟩
  · rintro _ ⟨x,hx,rfl⟩; exact angular_norm δ x
  · rintro _ ⟨x,hx,rfl⟩; exact angle_near δ x hδ.le (hsmall hx)
  · intro z hz r hr hr'
    exact angle_lower μ δ L hδ hL hLower hz hr hr'

theorem density_from_real_cantor (priorC : RealCantorInput) (priorA : CauchyAnalyticInput)
    (priorB : BernsteinInput) (priorP : PolynomialPeakInput) :
    ∀ b : Coeff, ∀ ε>0, ∃ q : Coeff, ModSupport q ∧ ‖q-b‖<ε :=
  modulus_support_dense (canton_scale priorC) priorA priorB priorP
end
end KMW
#print axioms KMW.canton_scale
#print axioms KMW.density_from_real_cantor
