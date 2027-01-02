import Mean
import CoreLower

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Classical
namespace AV

def core (j : ℕ) := Icc (θ j-δ j) (θ j+δ j)
theorem core_len (j : ℕ) : len (core j)=2*δ j := by
  unfold core; rw [len_Icc (by linarith [δ_pos j])]; ring
theorem core_sub_E (j : ℕ) : core j⊆E j := by
  intro t ht
  change θ j-δ j≤t ∧ t≤θ j+δ j at ht
  change θ j-D j<t ∧ t<θ j+D j
  have hh := δ_small j
  constructor <;> linarith [ht.1,ht.2,D_pos j]

theorem core_mean_upper (j : ℕ) : avg (core j) H≤4 := by
  let S := core j
  have hS : IsArc S := core_arc j
  obtain ⟨hi,hb⟩ := core_int j (β:=1/2) (by norm_num) (by norm_num)
  have heq : EqOn (fun t=>Real.exp ((1/2:ℝ)*H t))
      (fun t=>Real.exp ((1/2:ℝ)*hj j t)) S := fun t ht=>by dsimp; rw [H_at (core_sub_E j ht)]
  have he : IntegrableOn (fun t=>Real.exp ((1/2:ℝ)*H t)) S volume := by
    have hh := (integrableOn_Icc_iff_integrableOn_Ioo (f:=fun t=>Real.exp ((1/2:ℝ)*hj j t)) (μ:=volume)).mpr hi
    exact hh.congr_fun heq.symm measurableSet_Icc
  have hB : avg S (fun t=>Real.exp ((1/2:ℝ)*H t))≤2 := by
    apply avg_bound hS he
    rw [setIntegral_congr_fun (show MeasurableSet S from measurableSet_Icc) heq]
    change (∫ t in Icc (θ j-δ j) (θ j+δ j),_) ≤_
    rw [integral_Icc_eq_integral_Ioo,core_len]
    change (∫ t in J j,_)≤_
    convert hb using 1 <;> ring
  have hh := avg_mono hS (H_integrable hS) (he.const_mul 2)
    (fun t ht=>by linarith [Real.add_one_le_exp ((1/2:ℝ)*H t)])
  rw [avg_mul] at hh
  linarith

theorem core_mean_lower (j : ℕ) {a : ℝ} (ha : 1≤a)
    (hi : IntegrableOn (fun t=>Real.exp (a*H t)) (core j) volume) :
    n j≤avg (core j) (fun t=>Real.exp (a*H t)) := by
  let f := fun t:ℝ=>δ j/(ε j+|t-θ j|)
  have hf : Continuous f := by
    unfold f
    exact continuous_const.div (by fun_prop) (fun t=>(add_pos_of_pos_of_nonneg (ε_pos j) (abs_nonneg _)).ne')
  have hle (t : ℝ) (ht : t∈core j) : f t≤Real.exp (a*H t) := by
    have hh := H_nonneg t
    rw [H_at (core_sub_E j ht)]
    refine (le_max_right 1 (f t)).trans ?_
    change base (δ j) (ε j) (t-θ j) ≤ _
    rw [← Real.exp_log (base_pos _ _ _)]
    apply Real.exp_le_exp.mpr
    change hj j t≤a*hj j t
    exact le_mul_of_one_le_left (hj_nonneg j t) ha
  have h := setIntegral_mono_on hf.integrableOn_Icc hi measurableSet_Icc hle
  have h' := (core_lower j).trans h
  unfold avg
  rw [core_len]
  apply (le_div_iff₀ (by linarith [δ_pos j] : 0<2*δ j)).mpr
  rw [mul_comm (n j)]
  exact h' 

theorem RJ_model_ge {a : ℝ} (ha : 1≤a) : ¬ RJ (fun t=>a*H t) := by
  rintro ⟨C,hC,h⟩
  have hbound (j : ℕ) : n j≤C*Real.exp (a*4) := by
    obtain ⟨hi,he,hr⟩ := h (core j) (core_arc j)
    refine (core_mean_lower j ha he).trans (hr.trans ?_)
    rw [avg_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (core_mean_upper j) (by linarith))) hC.le
  obtain ⟨j,hj⟩ := exists_nat_gt (C*Real.exp (a*4))
  have hh := hbound j
  unfold n at hh
  linarith

theorem RJ_model (a : ℝ) : RJ (fun t=>a*H t) ↔ a<1 := by
  constructor
  · intro h; by_contra! hh; exact RJ_model_ge hh h
  · exact RJ_model_lt

theorem RJ_transfer {f g : ℝ→ℝ} (hf : Measurable f) (hg : Measurable g)
    {K : ℝ} (hK : 0≤K) (hclose : ∀ t∈arc, |f t-g t|≤K) (h : RJ f) :
    RJ g := by
  obtain ⟨C,hC,hh⟩ := h
  refine ⟨C*Real.exp (2*K),by positivity,?_⟩
  intro S hS
  obtain ⟨hi,he,hr⟩ := hh S hS
  have hk (t : ℝ) (ht : t∈S) := abs_le.mp (hclose t (arc_sub hS ht))
  have hg1 : IntegrableOn g S volume := by
    refine integralOn_bounded hS hg (hi.abs.add (integrableOn_const (arc_finite hS))) ?_
    intro t ht
    change |g t|≤|f t|+K
    calc
      |g t| = |f t+(g t-f t)| := congrArg abs (by ring)
      _ ≤ |f t|+|g t-f t| := abs_add_le _ _
      _ ≤ _ := by rw [abs_sub_comm]; linarith [hclose t (arc_sub hS ht)]
  have hg2 : IntegrableOn (fun t=>Real.exp (g t)) S volume := by
    refine integralOn_bounded hS (Real.continuous_exp.measurable.comp hg) (he.const_mul (Real.exp K)) ?_
    intro t ht
    change |Real.exp (g t)|≤Real.exp K*Real.exp (f t)
    rw [abs_of_pos (Real.exp_pos _),← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(hk t ht).1])
  have hexp := avg_mono hS hg2 (he.const_mul (Real.exp K)) (fun t ht=>by
    change Real.exp (g t)≤Real.exp K*Real.exp (f t)
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(hk t ht).1]))
  rw [avg_mul] at hexp
  have hmean := avg_mono hS hi (hg1.add (integrableOn_const (C:=K) (arc_finite hS))) (fun t ht=>by
    change f t≤g t+K
    linarith [(hk t ht).2])
  change avg S f≤avg S (fun t=>g t+K) at hmean
  rw [avg_add hg1 (integrableOn_const (arc_finite hS)),avg_const hS K] at hmean
  refine ⟨hg1,hg2,hexp.trans ?_⟩
  calc Real.exp K*avg S (fun t=>Real.exp (f t)) ≤ Real.exp K*(C*Real.exp (avg S f)) :=
      mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le
    _ ≤ Real.exp K*(C*Real.exp (avg S g+K)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmean) hC.le) (Real.exp_pos _).le
    _ = _ := by rw [Real.exp_add,show 2*K=K+K by ring,Real.exp_add]; ring

end AV
