import MomentLaw
import Mart
import Abel
import HarmLower
open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped ENNReal Topology
namespace CMVW
noncomputable section
def diffW (n : ℕ) (ω : Ω) : ℝ := W (Y ω (n+1))^2-W (Y ω n)^2
def qW (n : ℕ) (ω : Ω) : ℝ := avg (fun i=>W (ys n i ω)^2-W (Y ω n)^2)
lemma diffW_F (n : ℕ) : Measurable[F (n+1)] (diffW n) := by
  exact (((z_meas (Or.inl rfl)).comp (Y_F (n+1))).pow_const 2).sub
    (((z_meas (Or.inl rfl)).comp ((Y_F n).mono (F.mono (Nat.le_succ n)) le_rfl)).pow_const 2)
lemma qW_F (n : ℕ) : Measurable[F n] (qW n) := by
  unfold qW avg
  exact (Finset.measurable_fun_sum _ fun i _=>(((z_meas (Or.inl rfl)).comp (ys_F n i)).pow_const 2).sub (((z_meas (Or.inl rfl)).comp (Y_F n)).pow_const 2)).div_const _
lemma qW_meas (n : ℕ) : Measurable (qW n) := (qW_F n).mono (F.le n) le_rfl
lemma diffW_meas (n : ℕ) : Measurable (diffW n) := (diffW_F n).mono (F.le (n+1)) le_rfl
lemma w_change_bound (n : ℕ) (i : Fin 4) (ω : Ω) :
    |W (ys n i ω)^2-W (Y ω n)^2|≤4*W (Y ω n)+4 := by
  have hy : |Y ω n|≤(((n+1:ℕ):ℝ)-1)/2 := by push_cast; linarith [Y_bound ω n]
  have h : |ys n i ω-Y ω n|≤2 := jump (n:=n+1) (d:=step (Y ω n) i) (by omega) hy (step_abs _ _).le
  exact sq_abs_step (W_nonneg _) (exc_jump (Or.inl rfl) h)
lemma diffW_bound (n : ℕ) (ω : Ω) : |diffW n ω|≤4*W (Y ω n)+4 :=
  w_change_bound n (ω n) ω
lemma qW_bound (n : ℕ) (ω : Ω) : |qW n ω|≤4*W (Y ω n)+4 := by
  apply abs_le.mpr
  have L := avg_mono (f:=fun _ : Fin 4=> -(4*W (Y ω n)+4))
    (g:=fun i=>W (ys n i ω)^2-W (Y ω n)^2) (fun i=>(abs_le.mp (w_change_bound n i ω)).1)
  have U := avg_mono (f:=fun i=>W (ys n i ω)^2-W (Y ω n)^2)
    (g:=fun _ : Fin 4=>4*W (Y ω n)+4) (fun i=>(abs_le.mp (w_change_bound n i ω)).2)
  simpa only [avg_const,qW] using And.intro L U
lemma diffW_int (n : ℕ) : Integrable (diffW n) μ :=
  (z_sq_int (Or.inl rfl) (n+1)).sub (z_sq_int (Or.inl rfl) n)
lemma qW_int (n : ℕ) : Integrable (qW n) μ := by
  apply integrable_bounded (qW_meas n) (4*(200+(n:ℝ)/2)+4)
  intro ω
  exact (qW_bound n ω).trans (by linarith [z_bound (Or.inl rfl : W=W ∨ W=V) (Y_bound ω n)])
lemma cond_diffW (n : ℕ) : μ[diffW n|F n] =ᵐ[μ] qW n := by
  apply cond_step n (fun i ω=> W (ys n i ω)^2-W (Y ω n)^2)
  · intro i
    exact ((((z_meas (Or.inl rfl)).comp (ys_F n i)).pow_const 2).sub
      (((z_meas (Or.inl rfl)).comp (Y_F n)).pow_const 2)).stronglyMeasurable
  · intro i
    apply integrable_bounded ((((z_meas (Or.inl rfl)).comp (ys_meas n i)).pow_const 2).sub
      (((z_meas (Or.inl rfl)).comp (Y_meas n)).pow_const 2)) (4*(200+(n:ℝ)/2)+4)
    intro ω
    exact (w_change_bound n i ω).trans (by linarith [z_bound (Or.inl rfl : W=W ∨ W=V) (Y_bound ω n)])
lemma qW_drift {n : ℕ} (hn : 800≤n) (ω : Ω) : qW n ω ≤ 17-W (Y ω n)/2 := by
  have hy : |Y ω n|≤(((n+1:ℕ):ℝ)-1)/2 := by push_cast; linarith [Y_bound ω n]
  exact avg_sq_drift (n:=n+1) (Or.inl rfl) (by omega) hy
def noise (n : ℕ) (ω : Ω) : ℝ := (diffW (n+800) ω-qW (n+800) ω)/((n:ℝ)+800)
def Fshift : Filtration ℕ (inferInstance : MeasurableSpace Ω) where
  seq n := F (n+800)
  mono' n m h := F.mono (by omega)
  le' n := F.le _
lemma Fshift_apply (n : ℕ) : Fshift n = F (n+800) := rfl
lemma noise_F (n : ℕ) : Measurable[Fshift (n+1)] (noise n) := by
  have h : n+1+800=n+800+1 := by omega
  rw [Fshift_apply,h]
  exact ((diffW_F (n+800)).sub ((qW_F (n+800)).mono (F.mono (by omega)) le_rfl)).div_const _
lemma noise_meas (n : ℕ) : Measurable (noise n) := (noise_F n).mono (Fshift.le (n+1)) le_rfl
lemma noise_center (n : ℕ) : μ[noise n|Fshift n] =ᵐ[μ] 0 := by
  have a : noise n = ((n:ℝ)+800)⁻¹ • (diffW (n+800)-qW (n+800)) := by
    funext ω; simp [noise,div_eq_mul_inv,mul_comm]
  rw [Fshift_apply,a]
  refine (condExp_smul _ _ _).trans ?_
  have h := condExp_sub (diffW_int (n+800)) (qW_int (n+800)) (F (n+800))
  have g := condExp_of_stronglyMeasurable (F.le (n+800)) (qW_F (n+800)).stronglyMeasurable (qW_int (n+800))
  filter_upwards [h,cond_diffW (n+800)] with ω hω h'ω
  rw [Pi.smul_apply,hω,Pi.sub_apply,h'ω,g,sub_self,smul_zero,Pi.zero_apply]
lemma noise_num (n : ℕ) (ω : Ω) :
    |diffW (n+800) ω-qW (n+800) ω|≤8*W (Y ω (n+800))+8 := by
  have a := abs_le.mp (diffW_bound (n+800) ω)
  have b := abs_le.mp (qW_bound (n+800) ω)
  exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma noise_abs (n : ℕ) (ω : Ω) :
    |noise n ω|≤(8*W (Y ω (n+800))+8)/((n:ℝ)+800) := by
  rw [noise,abs_div,abs_of_pos (by positivity : 0<(n:ℝ)+800)]
  exact div_le_div_of_nonneg_right (noise_num n ω) (by positivity)
lemma noise_sq (n : ℕ) (ω : Ω) :
    noise n ω^2 ≤ 128*(W (Y ω (n+800))^2+1)/((n:ℝ)+800)^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (noise_abs n ω) 2
  rw [sq_abs,div_pow] at h
  refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  nlinarith [sq_nonneg (W (Y ω (n+800))-1)]
lemma noise_int2 (n : ℕ) : Integrable (fun ω=>noise n ω^2) μ := by
  apply integrable_bounded ((noise_meas n).pow_const 2)
    (128*((200+((n+800:ℕ):ℝ)/2)^2+1)/((n:ℝ)+800)^2)
  intro ω
  rw [abs_of_nonneg (sq_nonneg _)]
  refine (noise_sq n ω).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ (W_nonneg _)
    (z_bound (Or.inl rfl : W=W ∨ W=V) (Y_bound ω (n+800))) 2) le_rfl) (by norm_num)
lemma noise_series : Summable (fun n=>∫ ω, noise n ω^2 ∂μ) := by
  let C := 128*(2048*Mconst+1)
  have hs : Summable (fun n : ℕ=> C * (((n:ℝ)+800)^2)⁻¹) := by
    have H := (Real.summable_nat_pow_inv (p:=2)).mpr (by decide)
    have inj : Function.Injective (fun n : ℕ=>n+800) := by intro a b h; exact Nat.add_right_cancel h
    simpa [Function.comp_def] using (H.comp_injective inj).mul_left C
  apply hs.of_nonneg_of_le (fun n=>integral_nonneg fun ω=>sq_nonneg _)
  intro n
  have hi1 : Integrable (fun ω=>W (Y ω (n+800))^2+1) μ :=
    (z_sq_int (Or.inl rfl) (n+800)).add (integrable_const (1:ℝ))
  have hi : Integrable (fun ω=>128*(W (Y ω (n+800))^2+1)/((n:ℝ)+800)^2) μ :=
    (hi1.const_mul 128).div_const _
  have h := integral_mono (noise_int2 n) hi (noise_sq n)
  rw [integral_div,integral_const_mul,integral_add (z_sq_int (Or.inl rfl) (n+800)) (integrable_const _),integral_const] at h
  simp at h
  rw [←div_eq_mul_inv]
  refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  dsimp [C]
  linarith [z_sq_uniform (Or.inl rfl : W=W ∨ W=V) (n+800)]
lemma noise_conv : ∀ᵐ ω ∂μ, ∃ c : ℝ, Tendsto (fun n=>∑ i∈range n, noise i ω) atTop (𝓝 c) :=
  martingale_series Fshift noise (fun n=>(noise_F n).stronglyMeasurable) noise_int2 noise_center noise_series
end
end CMVW
