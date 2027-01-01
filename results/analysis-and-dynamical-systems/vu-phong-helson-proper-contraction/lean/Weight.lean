import CZero
import StrictSup
import Mathlib.Analysis.SpecialFunctions.Exp
open Filter Topology Set
namespace Helson
noncomputable section
def weight (n : ℤ) : ℝ := 1+(1+Real.exp (-(n:ℝ)))⁻¹
lemma weight_pos (n : ℤ) : 0 < weight n := by unfold weight; positivity
lemma weight_bound (n : ℤ) : weight n≤2 := by
  have := Real.exp_pos (-(n:ℝ))
  unfold weight
  have : (1+Real.exp (-(n:ℝ)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  linarith
lemma weight_mono : StrictMono weight := by
  intro a b hab
  unfold weight
  apply add_lt_add_right
  apply inv_lt_inv₀ (by positivity) (by positivity) |>.mpr
  exact add_lt_add_right (Real.exp_lt_exp.mpr (by exact neg_lt_neg (by exact_mod_cast hab))) _
lemma weighted_vanish (g : C0) : Tendsto (fun n : ℤ=> (weight n:ℂ)*g n) cofinite (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (tendsto_const_nhds (x:=(2:ℝ))).mul ((continuous_norm.tendsto 0).comp (vanish g))
  simp only [norm_zero,mul_zero] at h
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ h
  exact Eventually.of_forall fun n => by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos n)]
    exact mul_le_mul_of_nonneg_right (weight_bound n) (norm_nonneg _)
def weighted (g : C0) : C0 := ofSeq (fun n=> (weight n:ℂ)*g n) (weighted_vanish g)
@[simp] lemma weighted_apply (g : C0) (n : ℤ) : weighted g n=(weight n:ℂ)*g n := rfl
lemma weighted_bound (g : C0) : ‖weighted g‖≤2*‖g‖ := by
  apply norm_le (by positivity)
  intro n
  rw [weighted_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos n)]
  exact mul_le_mul (weight_bound n) (coord_le g n) (norm_nonneg _) (by norm_num)
def weightL : C0 →L[ℂ] C0 := LinearMap.mkContinuous
  {toFun:=weighted,map_add':=fun a b=>by ext n; simp [weighted_apply,mul_add],map_smul':=fun a b=>by ext n; change (weight n:ℂ)*(a*b n)=a*((weight n:ℂ)*b n); ring} 2 weighted_bound
@[simp] lemma weightL_apply (g : C0) : weightL g=weighted g := rfl
lemma weighted_strict (g : C0) (hg : g≠0) : ‖weighted (shift 1 g)‖ < ‖weighted g‖ := by
  have hne : ∃ n : ℤ, g (n+1)≠0 := by
    by_contra hn
    push_neg at hn
    apply hg
    ext n
    simpa using hn (n-1)
  obtain ⟨i,hi⟩:=hne
  have hi' : 0 < ‖weighted (shift 1 g) i‖ := by
    rw [weighted_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos i),shift_apply]
    exact mul_pos (weight_pos i) (norm_pos_iff.mpr hi)
  have hvan : Tendsto (fun n=>‖weighted (shift 1 g) n‖) cofinite (𝓝 0) := by
    simpa only [norm_zero,Function.comp_def] using (continuous_norm.tendsto 0).comp (vanish (weighted (shift 1 g)))
  obtain ⟨k,hk,hkp⟩:=HelsonAux.attained hvan hi'
  have H := norm_le hkp.le hk
  have gk : 0<‖g (k+1)‖ := by
    rw [weighted_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos k),shift_apply] at hkp
    by_contra hn; have he := le_antisymm (le_of_not_gt hn) (norm_nonneg (g (k+1))); simp [he] at hkp
  apply H.trans_lt
  calc
    ‖weighted (shift 1 g) k‖ = weight k*‖g (k+1)‖ := by rw [weighted_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos k),shift_apply]
    _ < weight (k+1)*‖g (k+1)‖ := mul_lt_mul_of_pos_right (weight_mono (by omega)) gk
    _ = ‖weighted g (k+1)‖ := by rw [weighted_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos _)]
    _ ≤ ‖weighted g‖ := coord_le _ _
end
end Helson
