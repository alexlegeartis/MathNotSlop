import AvgBounds
import CondStep
import Tail
import Return
open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped ENNReal
namespace CMVW
noncomputable section
lemma z_meas {z : ℝ→ℝ} (hz : z=W ∨ z=V) : Measurable z := by
  rcases hz with rfl|rfl
  · unfold W; fun_prop
  · unfold V; fun_prop
lemma z_pos {z : ℝ→ℝ} (hz : z=W ∨ z=V) (y : ℝ) : 0≤z y := by
  rcases hz with rfl|rfl
  · exact W_nonneg _
  · exact V_nonneg _
lemma z_bound {z : ℝ→ℝ} (hz : z=W ∨ z=V) {y b : ℝ} (h : |y|≤b) :
    z y≤200+b := by
  have hp := abs_nonneg y
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rcases hz with rfl|rfl <;> simp only [W,V,K,max_le_iff] <;> constructor <;> linarith
def ys (n : ℕ) (i : Fin 4) (ω : Ω) : ℝ := next (n+1) (Y ω n) (step (Y ω n) i)
lemma ys_F (n : ℕ) (i : Fin 4) : Measurable[F n] (ys n i) :=
  @next_meas Ω (F n) _ _ (Y_F n) (@step_meas Ω (F n) _ _ (Y_F n) measurable_const) _
lemma ys_meas (n : ℕ) (i : Fin 4) : Measurable (ys n i) := (ys_F n i).mono (F.le n) le_rfl
lemma ys_bound (n : ℕ) (i : Fin 4) (ω : Ω) : |ys n i ω|≤(n:ℝ)/2+1 := by
  unfold ys next
  rw [abs_mul,abs_of_nonneg (show (0:ℝ)≤((n+1:ℕ):ℝ)/(((n+1:ℕ):ℝ)+1) by positivity)]
  have l : (0:ℝ)≤((n+1:ℕ):ℝ)/(((n+1:ℕ):ℝ)+1) := by positivity
  have u : ((n+1:ℕ):ℝ)/(((n+1:ℕ):ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  calc
    _ ≤ 1*|Y ω n+step (Y ω n) i| := mul_le_mul_of_nonneg_right u (abs_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact (abs_add_le ..).trans (by rw [step_abs]; linarith [Y_bound ω n])
lemma cond_Y_succ (n : ℕ) (f : ℝ→ℝ) (hf : Measurable f)
    (hi : ∀ i, Integrable (fun ω=>f (ys n i ω)) μ) :
    μ[(fun ω=>f (Y ω (n+1)))|F n] =ᵐ[μ] fun ω=>avg (fun i=>f (ys n i ω)) :=
  cond_step n (fun i ω=>f (ys n i ω)) (fun i=>(hf.comp (ys_F n i)).stronglyMeasurable) hi
def exZ (z : ℝ→ℝ) (n : ℕ) (ω : Ω) : ℝ := exp (z (Y ω n)/32)
lemma exZ_int {z : ℝ→ℝ} (hz : z=W ∨ z=V) (n : ℕ) : Integrable (exZ z n) μ := by
  apply integrable_bounded (measurable_exp.comp (((z_meas hz).comp (Y_meas n)).div_const 32)) (exp ((200+(n:ℝ)/2)/32))
  intro ω
  simp only [Function.comp_apply]
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (by linarith [z_bound hz (Y_bound ω n)])
lemma exZ_ys_int {z : ℝ→ℝ} (hz : z=W ∨ z=V) (n : ℕ) (i : Fin 4) :
    Integrable (fun ω=>exp (z (ys n i ω)/32)) μ := by
  apply integrable_bounded ((measurable_exp.comp (((z_meas hz).comp (ys_meas n i)).div_const 32))) (exp ((200+(n:ℝ)/2+1)/32))
  intro ω
  simp only [Function.comp_apply]
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (by linarith [z_bound hz (ys_bound n i ω)])
lemma exZ_step {z : ℝ→ℝ} (hz : z=W ∨ z=V) {n : ℕ} (hn : 800≤n) :
    (∫ ω, exZ z (n+1) ω ∂μ) ≤
      (255/256)*(∫ ω, exZ z n ω ∂μ)+exp (4/32) := by
  have H := cond_Y_succ n (fun y=>exp (z y/32))
    (measurable_exp.comp ((z_meas hz).div_const 32)) (exZ_ys_int hz n)
  change μ[exZ z (n+1)|F n] =ᵐ[μ] fun ω=>avg (fun i=>exp (z (ys n i ω)/32)) at H
  rw [←integral_condExp (F.le n),integral_congr_ae H]
  have hi : Integrable (fun ω=>avg (fun i=>exp (z (ys n i ω)/32))) μ := integrable_condExp.congr H
  have hj := ((exZ_int hz n).const_mul (255/256:ℝ)).add (integrable_const (exp (4/32)))
  have arg : (∫ ω, avg (fun i=> exp (z (ys n i ω)/32)) ∂μ) ≤
      ∫ ω, (255/256)*exZ z n ω+exp (4/32) ∂μ := by
    apply integral_mono hi hj
    intro ω
    have hy : |Y ω n|≤(((n+1:ℕ):ℝ)-1)/2 := by push_cast; linarith [Y_bound ω n]
    exact avg_contract (n:=n+1) hz (by omega) hy
  rw [integral_add ((exZ_int hz n).const_mul _) (integrable_const _),integral_const_mul,integral_const] at arg
  simpa using arg
def Mconst : ℝ := exp (600/32)+256*exp (4/32)
lemma Mconst_nonneg : 0≤Mconst := by unfold Mconst; positivity
lemma moment_uniform {z : ℝ→ℝ} (hz : z=W ∨ z=V) (n : ℕ) :
    (∫ ω, exZ z n ω ∂μ) ≤ Mconst := by
  have init (k : ℕ) (hk : k≤800) : (∫ ω, exZ z k ω ∂μ) ≤ Mconst := by
    have kn : (k:ℝ)≤800 := by exact_mod_cast hk
    have h : (∫ ω, exZ z k ω ∂μ) ≤ ∫ ω : Ω, exp (600/32) ∂μ :=
      integral_mono (exZ_int hz k) (integrable_const _) fun ω=>exp_le_exp.mpr (by linarith [z_bound hz (Y_bound ω k)])
    simp at h
    exact h.trans (by unfold Mconst; exact le_add_of_nonneg_right (by positivity))
  induction n with
  | zero => exact init 0 (by decide)
  | succ n ih =>
    by_cases hn : 800≤n
    · have h := exZ_step hz hn
      have m := mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ)≤255/256)
      unfold Mconst at *
      linarith [exp_pos (600/32:ℝ)]
    · exact init _ (by omega)
lemma z_sq_int {z : ℝ→ℝ} (hz : z=W ∨ z=V) (n : ℕ) :
    Integrable (fun ω=>z (Y ω n)^2) μ := by
  apply integrable_bounded (((z_meas hz).comp (Y_meas n)).pow_const 2) ((200+(n:ℝ)/2)^2)
  intro ω
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (z_pos hz _) (z_bound hz (Y_bound ω n)) _
lemma z_sq_uniform {z : ℝ→ℝ} (hz : z=W ∨ z=V) (n : ℕ) :
    (∫ ω, z (Y ω n)^2 ∂μ) ≤ 2048*Mconst := by
  have a : (∫ ω, z (Y ω n)^2 ∂μ) ≤ ∫ ω, 2048*exZ z n ω ∂μ := by
    apply integral_mono (z_sq_int hz n) ((exZ_int hz n).const_mul _)
    intro ω
    have h := Real.pow_div_factorial_le_exp (z (Y ω n)/32) (show 0≤z (Y ω n)/32 from div_nonneg (z_pos hz _) (by norm_num)) 2
    norm_num at h
    unfold exZ
    linarith
  rw [integral_const_mul] at a
  exact a.trans (mul_le_mul_of_nonneg_left (moment_uniform hz n) (by norm_num))
lemma z_int {z : ℝ→ℝ} (hz : z=W ∨ z=V) (n : ℕ) :
    Integrable (fun ω=>z (Y ω n)) μ := by
  apply integrable_bounded ((z_meas hz).comp (Y_meas n)) (200+(n:ℝ)/2)
  intro ω
  simp only [Function.comp_apply]
  rw [abs_of_nonneg (z_pos hz _)]
  exact z_bound hz (Y_bound ω n)
lemma z_uniform {z : ℝ→ℝ} (hz : z=W ∨ z=V) (n : ℕ) :
    (∫ ω, z (Y ω n) ∂μ) ≤ 32*Mconst := by
  have a : (∫ ω, z (Y ω n) ∂μ) ≤ ∫ ω, 32*exZ z n ω ∂μ := by
    apply integral_mono (z_int hz n) ((exZ_int hz n).const_mul _)
    intro ω
    have h := Real.pow_div_factorial_le_exp (z (Y ω n)/32) (show 0≤z (Y ω n)/32 from div_nonneg (z_pos hz _) (by norm_num)) 1
    norm_num at h
    unfold exZ
    linarith
  rw [integral_const_mul] at a
  exact a.trans (mul_le_mul_of_nonneg_left (moment_uniform hz n) (by norm_num))
lemma relative_returns : ∀ᵐ ω ∂μ, ∃ C : ℝ, ∃ᶠ n in atTop, |Y ω n|≤C := by
  apply returns_ae μ (fun n ω=>Y ω n) Y_meas Y_int
  refine ⟨200+64*Mconst,fun n=>?_⟩
  have a : (∫ ω, |Y ω n| ∂μ) ≤ ∫ ω, (200+W (Y ω n))+V (Y ω n) ∂μ :=
    integral_mono (Y_int n).abs (((integrable_const _).add (z_int (Or.inl rfl) n)).add (z_int (Or.inr rfl) n)) (fun ω=>abs_y _)
  have ih : Integrable (fun ω => (200:ℝ)+W (Y ω n)) μ := (integrable_const (200:ℝ)).add (z_int (Or.inl rfl) n)
  rw [integral_add ih (z_int (Or.inr rfl) n),
    integral_add (integrable_const (200:ℝ)) (z_int (Or.inl rfl) n),integral_const] at a
  simp at a
  linarith [z_uniform (Or.inl rfl : W=W ∨ W=V) n,z_uniform (Or.inr rfl : V=W ∨ V=V) n]
lemma W_tail : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, W (Y ω n) ≤ 96*log ((n:ℝ)+1) :=
  exp_tail μ (fun n ω=>W (Y ω n)) (fun n=>(z_meas (Or.inl rfl)).comp (Y_meas n))
    (exZ_int (Or.inl rfl)) ⟨Mconst,Mconst_nonneg,moment_uniform (Or.inl rfl)⟩
end
end CMVW
