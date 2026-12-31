import SupportEstimate
namespace Baz
open Set Metric
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Nearest point of a convex set is a supporting point in the outward
direction: direct first variation along every segment. -/
lemma nearest_inner {K : Set E} (hK : Convex ℝ K) {x p : E} (hp : p∈K)
    (hmin : ∀ y∈K, dist x p ≤ dist x y) {y : E} (hy : y∈K) :
    ⟪x-p,y-p⟫_ℝ ≤ 0 := by
  by_contra! h
  let t : ℝ := min 1 (⟪x-p,y-p⟫_ℝ/(‖y-p‖^2+1))
  have ht : 0<t := lt_min zero_lt_one (div_pos h (by positivity))
  have ht1 : t≤1 := min_le_left _ _
  have ht2 : t≤⟪x-p,y-p⟫_ℝ/(‖y-p‖^2+1) := min_le_right _ _
  have htm := (le_div_iff₀ (show 0<‖y-p‖^2+1 by positivity)).mp ht2
  have hz : (1-t) • p+t • y ∈ K :=
    hK hp hy (by linarith) ht.le (by ring)
  have hdist := hmin _ hz
  simp only [dist_eq_norm] at hdist
  have he : x-((1-t) • p+t • y)=(x-p)-t • (y-p) := by
    module
  rw [he] at hdist
  have hh := pow_le_pow_left₀ (norm_nonneg _) hdist 2
  rw [norm_sub_sq_real (x-p) (t • (y-p)),norm_smul,Real.norm_eq_abs,abs_of_pos ht,real_inner_smul_right] at hh
  have hnon : 0 ≤ t*(t*‖y-p‖^2-2*⟪x-p,y-p⟫_ℝ) := by nlinarith
  have hpos := nonneg_of_mul_nonneg_right hnon ht
  nlinarith

lemma nearest_is_support {d : ℝ} (A : WB E d) {x p : E}
    (hp : p∈A.K) (hxp : x≠p) (hmin : ∀ y∈A.K, dist x p≤dist x y) :
    let u : E := ‖x-p‖⁻¹ • (x-p)
    ‖u‖=1 ∧ Maximizes A.K u p := by
  let u := ‖x-p‖⁻¹ • (x-p)
  have hn : 0<‖x-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxp)
  refine ⟨?_,hp,?_⟩
  · simp [u,norm_smul,hn.ne']
  · intro y hy
    have hh := nearest_inner A.convex hp hmin hy
    rw [real_inner_comm,inner_sub_left] at hh
    change ⟪y,u⟫_ℝ≤⟪p,u⟫_ℝ
    simp only [u,real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (sub_nonpos.mp hh) (by positivity)

/-- Diameter midpoint supplies a strictly smaller uniform radius. -/
lemma midpoint_radius {d : ℝ} (hd : 0<d) (A : WB E d)
    {a b : E} (ha : a∈A.K) (hb : b∈A.K) (hab : dist a b=d) :
    ∀ x∈A.K, dist x ((1/2:ℝ) • (a+b)) ≤ (9/10:ℝ)*d := by
  intro x hx
  let c := (1/2:ℝ) • (a+b)
  have h1 := A.bound x hx a ha
  have h2 := A.bound x hx b hb
  simp only [dist_eq_norm] at h1 h2 hab ⊢
  have hs1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hs2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hadd : (x-a)+(x-b)=(2:ℝ) • (x-c) := by
    dsimp [c]; module
  have hsub : (x-a)-(x-b)=-(a-b) := by abel
  have hh := norm_add_sq_real (x-a) (x-b)
  have hi := norm_sub_sq_real (x-a) (x-b)
  rw [hadd,norm_smul,show ‖(2:ℝ)‖=2 by norm_num] at hh
  rw [hsub,norm_neg,hab] at hi
  change ‖x-c‖≤(9/10:ℝ)*d
  by_contra! h
  have hlt := pow_lt_pow_left₀ h (show 0≤(9/10:ℝ)*d by positivity) (by decide : 2≠0)
  nlinarith

end Baz
