import Matrix
import Fixed
noncomputable section
open scoped ZeroAtInfty
open Filter Set Topology Finset
namespace GG
variable {𝕜 : Type*} [RCLike 𝕜]

def diagAvg (P : ℕ → ℝ) (N : ℕ) : ℝ :=
  (N:ℝ)⁻¹ * ∑ n ∈ range N, P n

theorem avg_coord {T : C0 𝕜 →L[𝕜] C0 𝕜} (hp : Positive T) (N i j : ℕ) :
    Avg T N (e 𝕜 j) i = ((diagAvg (fun n => q T n i j) N : ℝ) : 𝕜) := by
  change ev i (Avg T N (e 𝕜 j)) = _
  unfold Avg diagAvg
  rw [RCLike.ofReal_mul,RCLike.ofReal_inv,RCLike.ofReal_natCast,RCLike.ofReal_sum,map_smul,map_sum,smul_eq_mul]
  congr 1
  apply sum_congr rfl
  intro n hn
  exact (q_real hp n i j).symm

theorem avg_nonneg {T : C0 𝕜 →L[𝕜] C0 𝕜} (hp : Positive T) (N i j : ℕ) :
    0 ≤ diagAvg (fun n => q T n i j) N :=
  mul_nonneg (by positivity) (sum_nonneg (fun _ _ => q_nonneg hp _ _ _))

theorem mean_coord {T : C0 𝕜 →L[𝕜] C0 𝕜} (hp : Positive T) {j : ℕ} {h : C0 𝕜}
    (hh : Tendsto (fun N => Avg T N (e 𝕜 j)) atTop (𝓝 h)) (i : ℕ) :
    Tendsto (diagAvg (fun n => q T n i j)) atTop (𝓝 (RCLike.re (h i))) := by
  have HC : Tendsto (fun N => Avg T N (e 𝕜 j) i) atTop (𝓝 (h i)) :=
    ((ev i).continuous.tendsto h).comp hh
  have H := (RCLike.continuous_re.tendsto (h i)).comp HC
  change Tendsto (fun N => RCLike.re (Avg T N (e 𝕜 j) i)) atTop (𝓝 (RCLike.re (h i))) at H
  simpa only [avg_coord hp,RCLike.ofReal_re] using H

theorem mean_pos {T : C0 𝕜 →L[𝕜] C0 𝕜} (hp : Positive T) {j : ℕ} {h : C0 𝕜}
    (hh : Tendsto (fun N => Avg T N (e 𝕜 j)) atTop (𝓝 h)) : Pos h := by
  intro i
  constructor
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds (mean_coord hp hh i)
      (Eventually.of_forall fun N => avg_nonneg hp N i j)
  · have HC : Tendsto (fun N => Avg T N (e 𝕜 j) i) atTop (𝓝 (h i)) :=
      ((ev i).continuous.tendsto h).comp hh
    have H := (RCLike.continuous_im.tendsto (h i)).comp HC
    change Tendsto (fun N => RCLike.im (Avg T N (e 𝕜 j) i)) atTop (𝓝 (RCLike.im (h i))) at H
    simp only [avg_coord hp,RCLike.ofReal_im] at H
    exact tendsto_nhds_unique H tendsto_const_nhds

theorem mean_majorant {T : C0 𝕜 →L[𝕜] C0 𝕜} (hp : Positive T) {h : C0 𝕜}
    (hh : Pos h) (hf : T h = h) {j : ℕ} (hj : 0 < RCLike.re (h j)) :
    ∃ H : C0 𝕜, ∀ n i, ‖((T^n) (e 𝕜 j)) i‖ ≤ ‖H i‖ := by
  let r : ℝ := (RCLike.re (h j))⁻¹
  let H : C0 𝕜 := (r : 𝕜) • h
  have hr : 0 < r := inv_pos.mpr hj
  have hH (i : ℕ) : H i = ((r * RCLike.re (h i) : ℝ) : 𝕜) := by
    change (r : 𝕜) * h i = _
    rw [RCLike.ofReal_mul]
    exact congrArg (fun z : 𝕜 => (r : 𝕜) * z) (pos_real hh i).symm
  have hpos : Pos H := fun i => by
    rw [hH,RCLike.ofReal_re,RCLike.ofReal_im]
    exact ⟨mul_nonneg hr.le (hh i).1,rfl⟩
  have hfix : T H = H := by simp [H,hf]
  have hdiff : Pos (H - e 𝕜 j) := by
    intro i
    change 0 ≤ RCLike.re (H i - e 𝕜 j i) ∧ RCLike.im (H i - e 𝕜 j i) = 0
    rw [hH,e_apply]
    by_cases hi : i=j
    · subst i
      have hh1 : r * RCLike.re (h j) = 1 := inv_mul_cancel₀ hj.ne'
      simp [hh1]
    · simp [hi,RCLike.ofReal_re,RCLike.ofReal_im,mul_nonneg hr.le (hh i).1]
  have hpow (n : ℕ) : (T^n) H = H := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',ContinuousLinearMap.mul_apply,ih,hfix]
  refine ⟨H,fun n i => ?_⟩
  have B := (pow_pos hp hdiff n i).1
  rw [map_sub,ZeroAtInftyContinuousMap.sub_apply,hpow] at B
  change 0 ≤ (RCLike.reCLM : 𝕜 →L[ℝ] ℝ) (H i - ((T^n) (e 𝕜 j)) i) at B
  rw [map_sub] at B
  rw [pos_norm hpos i,q_norm hp]
  exact sub_nonneg.mp B

end GG
