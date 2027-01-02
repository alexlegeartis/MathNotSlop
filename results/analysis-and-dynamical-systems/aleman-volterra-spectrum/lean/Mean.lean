import Arcs

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Classical
namespace AV

def avg (S : Set ℝ) (f : ℝ→ℝ) : ℝ := (∫ t in S,f t)/len S

theorem avg_const {S : Set ℝ} (hS : IsArc S) (c : ℝ) :
    avg S (fun _=>c)=c := by
  unfold avg
  rw [setIntegral_const,smul_eq_mul]
  change len S*c/len S=c
  field_simp [(len_pos hS).ne']

theorem avg_mono {S : Set ℝ} (hS : IsArc S) {f g : ℝ→ℝ}
    (hf : IntegrableOn f S volume) (hg : IntegrableOn g S volume) (hle : ∀ t∈S,f t≤g t) :
    avg S f ≤ avg S g :=
  div_le_div_of_nonneg_right (setIntegral_mono_on hf hg (arc_meas hS) hle) (len_pos hS).le

theorem avg_nonneg {S : Set ℝ} (hS : IsArc S) {f : ℝ→ℝ} (h : ∀ t∈S,0≤f t) :
    0≤avg S f := by
  unfold avg
  apply div_nonneg _ (len_pos hS).le
  exact setIntegral_nonneg (arc_meas hS) h

theorem avg_add {S : Set ℝ} {f g : ℝ→ℝ} (hf : IntegrableOn f S volume) (hg : IntegrableOn g S volume) :
    avg S (fun t=>f t+g t)=avg S f+avg S g := by
  unfold avg; rw [integral_add hf hg,add_div]

theorem avg_sub_const {S : Set ℝ} (hS : IsArc S) {f : ℝ→ℝ} (hf : IntegrableOn f S volume) (c : ℝ) :
    avg S (fun t=>f t-c)=avg S f-c := by
  unfold avg
  rw [integral_sub hf (integrableOn_const (arc_finite hS)),sub_div,setIntegral_const,smul_eq_mul]
  change _ - len S*c/len S = _
  rw [mul_comm (len S) c,mul_div_cancel_right₀ _ (len_pos hS).ne']

theorem avg_mul {S : Set ℝ} (f : ℝ→ℝ) (c : ℝ) :
    avg S (fun t=>c*f t)=c*avg S f := by
  unfold avg; rw [integral_const_mul,mul_div_assoc]

theorem avg_bound {S : Set ℝ} (hS : IsArc S) {f : ℝ→ℝ}
    (hf : IntegrableOn f S volume) (C : ℝ) :
    (∫ t in S,f t)≤C*len S → avg S f≤C := by
  unfold avg
  exact (div_le_iff₀ (len_pos hS)).mpr

theorem integralOn_bounded {S : Set ℝ} (hS : IsArc S)
    {f : ℝ→ℝ} (hf : Measurable f) {g : ℝ→ℝ} (hg : IntegrableOn g S volume)
    (h : ∀ t∈S, |f t|≤g t) : IntegrableOn f S volume := by
  apply Integrable.mono' hg hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (arc_meas hS)] with t ht
  simpa only [Real.norm_eq_abs] using h t ht

def B : ℝ := 2*centerC (1/2)

theorem half_center {S : Set ℝ} (hS : IsArc S) :
    ∃ l : ℝ, 0≤l ∧ (∀ t∈S,l≤H t) ∧ IntegrableOn H S volume ∧
      avg S (fun t=>H t-l)≤B := by
  obtain ⟨l,hl,hlo,he,hee⟩ := centered_exp hS (β:=1/2) (by norm_num) (by norm_num)
  let f := fun t=>H t-l
  have hf : IntegrableOn f S volume := by
    refine integralOn_bounded hS (H_meas.sub measurable_const) (he.const_mul 2) ?_
    intro t ht
    have hh := sub_nonneg.mpr (hlo t ht)
    rw [abs_of_nonneg hh]
    linarith [Real.add_one_le_exp ((1/2:ℝ)*(H t-l))]
  have hh : IntegrableOn H S volume := by
    have heq : H = fun t=>f t+l := by funext t; simp [f]
    rw [heq]
    exact hf.add (integrableOn_const (arc_finite hS))
  have hav := avg_mono hS hf (he.const_mul 2) (fun t ht=>by linarith [Real.add_one_le_exp ((1/2:ℝ)*(H t-l))])
  change avg S f≤avg S (fun t=>2*Real.exp ((1/2:ℝ)*(H t-l))) at hav
  rw [avg_mul] at hav
  exact ⟨l,hl,hlo,hh,hav.trans (mul_le_mul_of_nonneg_left (avg_bound hS he _ hee) (by norm_num))⟩

theorem H_integrable {S : Set ℝ} (hS : IsArc S) : IntegrableOn H S volume := by
  obtain ⟨l,hl,hh,hi,hb⟩ := half_center hS
  exact hi

theorem H_mean_center {S : Set ℝ} (hS : IsArc S) (l : ℝ)
    (hlo : ∀ t∈S,l≤H t) :
    avg S (fun t=>H t-l) = avg S H-l ∧ 0≤avg S (fun t=>H t-l) := by
  exact ⟨avg_sub_const hS (H_integrable hS) l,avg_nonneg hS (fun t ht=>sub_nonneg.mpr (hlo t ht))⟩

def RJ (f : ℝ→ℝ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ S : Set ℝ, IsArc S →
    IntegrableOn f S volume ∧ IntegrableOn (fun t=>Real.exp (f t)) S volume ∧
    avg S (fun t=>Real.exp (f t)) ≤ C*Real.exp (avg S f)

theorem scale_exp {S : Set ℝ} (a l : ℝ) :
    avg S (fun t=>Real.exp (a*H t)) =
      Real.exp (a*l)*avg S (fun t=>Real.exp (a*(H t-l))) := by
  rw [← avg_mul]
  congr 1
  funext t
  rw [← Real.exp_add]
  congr 1; ring

theorem RJ_model_lt {a : ℝ} (ha : a<1) : RJ (fun t=>a*H t) := by
  by_cases hp : 0<a
  · refine ⟨centerC a,centerC_pos ha,?_⟩
    intro S hS
    obtain ⟨l,hl,hlo,hi,hb⟩ := centered_exp hS hp ha
    have hH := H_integrable hS
    have eq : (fun t=>Real.exp (a*H t)) = fun t=>Real.exp (a*l)*Real.exp (a*(H t-l)) := by
      funext t; rw [← Real.exp_add]; congr 1; ring
    refine ⟨hH.const_mul a,by rw [eq]; exact hi.const_mul _,?_⟩
    rw [scale_exp a l,avg_mul]
    have hmean := H_mean_center hS l hlo
    have hm : l≤avg S H := by linarith [hmean.1,hmean.2]
    calc Real.exp (a*l)*avg S (fun t=>Real.exp (a*(H t-l))) ≤ Real.exp (a*l)*centerC a :=
        mul_le_mul_of_nonneg_left (avg_bound hS hi _ hb) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [mul_comm (Real.exp (a*l))]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm hp.le)) (centerC_pos ha).le
  · have hn : a≤0 := le_of_not_gt hp
    refine ⟨Real.exp (-a*B),Real.exp_pos _,?_⟩
    intro S hS
    obtain ⟨l,hl,hlo,hH,hB⟩ := half_center hS
    let f := fun t=>Real.exp (a*(H t-l))
    have hle (t : ℝ) (ht : t∈S) : f t≤1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr (hlo t ht)))
    have hi : IntegrableOn f S volume := by
      apply integralOn_bounded hS (Real.continuous_exp.measurable.comp (measurable_const.mul (H_meas.sub measurable_const))) (integrableOn_const (C:=(1:ℝ)) (arc_finite hS))
      intro t ht
      change |Real.exp (a*(H t-l))|≤1
      rw [abs_of_pos (Real.exp_pos _)]
      exact hle t ht
    have eq : (fun t=>Real.exp (a*H t)) = fun t=>Real.exp (a*l)*f t := by
      funext t; unfold f; rw [← Real.exp_add]; congr 1; ring
    refine ⟨hH.const_mul a,by rw [eq]; exact hi.const_mul _,?_⟩
    rw [scale_exp a l,avg_mul]
    have hM := avg_mono hS hi (integrableOn_const (arc_finite hS)) hle
    rw [avg_const hS 1] at hM
    have hb' : a*l≤ -a*B+a*avg S H := by
      have hh := (H_mean_center hS l hlo).1
      rw [hh] at hB
      nlinarith [mul_le_mul_of_nonpos_left hB hn]
    calc
      Real.exp (a*l)*avg S f ≤ Real.exp (a*l) := mul_le_of_le_one_right (Real.exp_pos _).le hM
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hb' 

end AV
