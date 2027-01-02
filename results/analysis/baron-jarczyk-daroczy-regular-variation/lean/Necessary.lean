import Telescope
open Filter Set Topology Finset
namespace Dar
noncomputable section
lemma ratio_upper (U : UniformInput) {f : ℝ→ℝ} {ρ : ℝ} (hf : Positive f) (hr : Regular f)
    (hv : RV f ρ) (he : Equation f) :
    ∃ C : ℝ, ∀ᶠ x in atTop, x*f (x^2)/f x≤C := by
  obtain ⟨c,C,hc,hC,H⟩ := sum_bounds U hf hr hv
  refine ⟨2/c,?_⟩
  filter_upwards [H,eventually_ge_atTop (2:ℝ)] with x hx h2
  have hx0 : 0<x := by linarith
  have hfx := hf x hx0
  have hfy := hf (x+count x) (by positivity)
  have hf2 := hf (x^2) (by positivity)
  have H0 := hx.1
  rw [←telescope he hx0] at H0
  have H1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (floor_bounds h2).1 hc.le) hf2.le
  have H2 : c*(x*f (x^2))≤2*f x := by nlinarith only [H1,H0,hfy]
  apply (div_le_iff₀ hfx).mpr
  rw [show (2/c)*f x=(2*f x)/c by ring]
  exact (le_div_iff₀ hc).mpr (by nlinarith only [H2])
lemma ratio_lower (U : UniformInput) {f : ℝ→ℝ} {ρ : ℝ} (hf : Positive f) (hr : Regular f)
    (hv : RV f ρ) (he : Equation f) (hρ : ρ≤-1) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ x in atTop, c≤x*f (x^2)/f x := by
  obtain ⟨c,C,hc,hC,H⟩ := sum_bounds U hf hr hv
  refine ⟨1/(4*C),by positivity,?_⟩
  have ht := endpoint_ratio U hf hr hv
  have hρ' : (2:ℝ)^ρ<3/4 := by
    have H := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hρ
    rw [Real.rpow_neg_one] at H
    exact H.trans_lt (by norm_num)
  filter_upwards [H,eventually_ge_atTop (2:ℝ),ht.eventually (gt_mem_nhds hρ')] with x hx h2 htail
  have hx0 : 0<x := by linarith
  have hfx := hf x hx0
  have hf2 := hf (x^2) (by positivity)
  have H0 := hx.2
  rw [←telescope he hx0] at H0
  have H1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (floor_bounds h2).2 hC.le) hf2.le
  have H2 := (div_lt_iff₀ hfx).mp htail
  have H3 : f x≤4*C*(x*f (x^2)) := by nlinarith only [H0,H1,H2]
  apply (le_div_iff₀ hfx).mpr
  rw [show (1/(4*C))*f x=f x/(4*C) by ring]
  exact (div_le_iff₀ (by positivity : 0<4*C)).mpr (by nlinarith only [H3])
lemma necessary_index (U : UniformInput) (P : PotterInput) {f : ℝ→ℝ} {ρ : ℝ}
    (hf : Positive f) (hr : Regular f) (hv : RV f ρ) (he : Equation f) : ρ=-1 :=
  index_scalar (P f ρ hf hr hv) (ratio_upper U hf hr hv he) (ratio_lower U hf hr hv he)
def normSum (f : ℝ→ℝ) (x : ℝ) := ∑ n∈range (count x), (f (jump x n)/f (x^2))/x
lemma normSum_eq {f : ℝ→ℝ} (he : Equation f) {x : ℝ} (hx : 0<x) :
    normSum f x=(f x-f (x+count x))/(x*f (x^2)) := by
  unfold normSum
  rw [←sum_div,←sum_div,←telescope he hx]
  ring
lemma normSum_model (U : UniformInput) {f : ℝ→ℝ} (hf : Positive f) (hr : Regular f)
    (hv : RV f (-1)) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ x in atTop, |normSum f x-(1-x/(x+count x))|≤ε := by
  have H := (tendsto_pow_atTop (α:=ℝ) (n:=2) (by decide : (2:ℕ)≠0)).eventually
    (U f (-1) hf hr hv 1 6 (by norm_num) (by norm_num) ε hε)
  filter_upwards [H,eventually_ge_atTop (2:ℝ)] with x hx h2
  have hp : 0<x := by linarith
  have E (n : ℕ) (hn : n∈range (count x)) : |(f (jump x n)/f (x^2))/x-wt x n|≤ε/x := by
    have hM := mult_range h2 (mem_range.mp hn)
    have H := hx _ hM
    rw [div_mul_cancel₀ _ (pow_pos hp 2).ne',Real.rpow_neg_one] at H
    rw [wt_eq hp]
    have J : ((f (jump x n)/f (x^2))/x-x/jump x n)=
        (f (jump x n)/f (x^2)-(jump x n / x^2)⁻¹)/x := by
      field_simp [hp.ne',(jump_pos hp n).ne',(hf _ (pow_pos hp 2)).ne']
      <;> ring
    rw [J,abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right H hp.le
  unfold normSum
  rw [←wt_sum hp,←sum_sub_distrib]
  calc
    _ ≤ ∑ n∈range (count x), |(f (jump x n)/f (x^2))/x-wt x n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ n∈range (count x), ε/x := sum_le_sum E
    _ = (count x:ℝ)*(ε/x) := by simp
    _ ≤ ε := by
      have H := mul_le_mul_of_nonneg_right (floor_bounds h2).2 (div_nonneg hε.le hp.le)
      exact H.trans_eq (by field_simp)
lemma model_limit : Tendsto (fun x : ℝ=>1-x/(x+count x)) atTop (𝓝 (1/2)) := by
  have H : Tendsto (fun x : ℝ=>1+(count x:ℝ)/x) atTop (𝓝 2) := by simpa only [one_add_one_eq_two] using (floor_ratio.const_add (1:ℝ))
  have J := (tendsto_const_nhds (x:=(1:ℝ))).sub (H.inv₀ (by norm_num : (2:ℝ)≠0))
  have J' : Tendsto (fun x : ℝ=>1-(1+(count x:ℝ)/x)⁻¹) atTop (𝓝 (1/2)) := by convert J using 1 <;> norm_num
  refine J'.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have H0 : 0<x+count x := by positivity
  field_simp [hx.ne',H0.ne']
lemma normSum_limit (U : UniformInput) {f : ℝ→ℝ} (hf : Positive f) (hr : Regular f) (hv : RV f (-1)) :
    Tendsto (normSum f) atTop (𝓝 (1/2)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε=>?_
  have H := Metric.tendsto_nhds.mp model_limit (ε/2) (by positivity)
  filter_upwards [normSum_model U hf hr hv (show 0<ε/4 by positivity),H] with x h1 h2
  rw [Real.dist_eq] at h2 ⊢
  calc
    _ = |(normSum f x-(1-x/(x+count x)))+((1-x/(x+count x))-1/2)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ < ε := by linarith
lemma factor_ratio (U : UniformInput) {f : ℝ→ℝ} (hf : Positive f) (hr : Regular f)
    (hv : RV f (-1)) (he : Equation f) :
    Tendsto (fun x=>x*f (x^2)/f x) atTop (𝓝 1) := by
  have H := endpoint_ratio U hf hr hv
  rw [Real.rpow_neg_one] at H
  have J := ((tendsto_const_nhds (x:=(1:ℝ))).sub H).div (normSum_limit U hf hr hv) (by norm_num : (1/2:ℝ)≠0)
  have J' : Tendsto (fun x : ℝ=>(1-f (x+count x)/f x)/normSum f x) atTop (𝓝 1) := by
    change Tendsto (fun x : ℝ=>(1-f (x+count x)/f x)/normSum f x) atTop (𝓝 ((1-(2:ℝ)⁻¹)/(1/2))) at J
    simpa only [show (1-(2:ℝ)⁻¹)/(1/2)=1 by norm_num] using J
  have hd := (normSum_limit U hf hr hv).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  refine J'.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),hd] with x hx h
  have hfx := hf x hx
  have hf2 := hf (x^2) (by positivity)
  have H0 := normSum_eq he hx
  have H1 : f x-f (x+count x)≠0 := by
    intro e
    rw [H0,e,zero_div] at h
    linarith
  rw [H0]
  field_simp [hx.ne',hfx.ne',hf2.ne',H1]
  <;> ring
/-- Necessity in the original measurable-or-Baire regular-variation class. -/
theorem necessary (U : UniformInput) (P : PotterInput) {f : ℝ→ℝ} {ρ : ℝ} (hf : Positive f)
    (hr : Regular f) (hv : RV f ρ) (he : Equation f) :
    ρ=-1 ∧ Tendsto (fun x=>(x^2*f (x^2))/(x*f x)) atTop (𝓝 1) := by
  have H := necessary_index U P hf hr hv he
  refine ⟨H,?_⟩
  rw [H] at hv
  refine (factor_ratio U hf hr hv he).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  field_simp [hx.ne',(hf x hx).ne']
  <;> ring
end
end Dar
