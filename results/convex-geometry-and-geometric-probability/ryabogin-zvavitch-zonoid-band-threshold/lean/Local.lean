import Transforms

noncomputable section
open Set Metric MeasureTheory
open scoped RealInnerProductSpace
namespace RZ
variable {n : ℕ}

def normalize (w : E n) (hw : w ≠ 0) : S n :=
  ⟨‖w‖⁻¹ • w, by
    have hp : 0 < ‖w‖ := norm_pos_iff.mpr hw
    simp [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), hp.ne']⟩
@[simp] theorem coe_normalize (w : E n) (hw : w ≠ 0) : ((normalize w hw : S n) : E n) = ‖w‖⁻¹ • w := rfl

theorem point_outside (ξ x : S n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ v : S n, ε < |dot x v| ∧ dot ξ v ≠ 0 := by
  by_cases hx : dot ξ x = 0
  · let t : ℝ := (1 - ε) / 2
    have ht : 0 < t := by dsimp [t]; linarith
    let w : E n := (x : E n) + t • (ξ : E n)
    have heξ : ⟪(ξ : E n), w⟫ = t := by
      simp [w, inner_add_right, real_inner_smul_right, show ⟪(ξ : E n), (x : E n)⟫ = 0 from hx]
    have hxe : dot x ξ = 0 := by rwa [dot_comm]
    have hex : ⟪(x : E n), w⟫ = 1 := by
      simp [w, inner_add_right, real_inner_smul_right, show ⟪(x : E n), (ξ : E n)⟫ = 0 from hxe]
    have hw : w ≠ 0 := by intro h; rw [h, inner_zero_right] at hex; norm_num at hex
    have hp : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hb : ‖w‖ ≤ 1 + t := by
      calc
        ‖w‖ ≤ ‖(x : E n)‖ + ‖t • (ξ : E n)‖ := norm_add_le _ _
        _ = 1 + t := by simp [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    let v := normalize w hw
    refine ⟨v, ?_, ?_⟩
    · have hdot : dot x v = ‖w‖⁻¹ := by simp [dot, v, real_inner_smul_right, hex]
      rw [hdot, abs_of_pos (inv_pos.mpr hp), inv_eq_one_div, lt_div_iff₀ hp]
      have hmul := mul_le_mul_of_nonneg_left hb hε.le
      have hsmall : ε * (1 + t) < 1 := by
        dsimp [t]; nlinarith [mul_pos (sub_pos.mpr hε1) (show 0 < 2 - ε by linarith)]
      exact lt_of_le_of_lt hmul hsmall
    · have hdot : dot ξ v = ‖w‖⁻¹ * t := by simp [dot, v, real_inner_smul_right, heξ]
      rw [hdot]; exact mul_ne_zero (inv_ne_zero hp.ne') ht.ne'
  · exact ⟨x, by simpa using hε1, hx⟩

theorem dot_change (x y v : S n) : |dot x v - dot y v| ≤ dist x y := by
  change |⟪(x : E n), (v : E n)⟫ - ⟪(y : E n), (v : E n)⟫| ≤ ‖(x : E n) - (y : E n)‖
  rw [← inner_sub_left]
  simpa using abs_real_inner_le_norm ((x : E n) - (y : E n)) (v : E n)

theorem abs_dot_change (x y v : S n) : |dot x v| ≤ |dot y v| + dist x y := by
  calc
    |dot x v| = |dot x v - dot y v + dot y v| := by ring_nf
    _ ≤ |dot x v - dot y v| + |dot y v| := abs_add_le _ _
    _ ≤ |dot y v| + dist x y := by linarith [dot_change x y v]

-- A smooth even nonnegative bump in a strict polar cap, uniformly away
-- from the equator of ξ. The full ambient open set is symmetric.
theorem bump_outside (ξ x : S n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ r : ℝ, 0 < r ∧ ∃ f : F n, ES f ∧ Away ξ f ∧ (∀ u, 0 ≤ f u) ∧
      (∃ v, 0 < f v) ∧ ∀ y, dist x y < r → ∀ u ∈ Belt ε y, f u = 0 := by
  obtain ⟨v,hv,hvξ⟩ := point_outside ξ x hε hε1
  let r := (|dot x v| - ε) / 2
  let η := |dot ξ v| / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hη : 0 < η := half_pos (abs_pos.mpr hvξ)
  let U : Set (E n) := {w | ε + r < |⟪(x : E n), w⟫| ∧ η < |⟪(ξ : E n), w⟫|}
  have hU : IsOpen U := by
    change IsOpen ({w : E n | ε+r < |⟪(x : E n), w⟫|} ∩ {w : E n | η < |⟪(ξ : E n), w⟫|})
    exact (isOpen_lt continuous_const (continuous_const.inner continuous_id).abs).inter
      (isOpen_lt continuous_const (continuous_const.inner continuous_id).abs)
  have hvU : (v : E n) ∈ U := by
    change ε + r < |dot x v| ∧ η < |dot ξ v|
    constructor
    · dsimp [r]; linarith
    · exact half_lt_self (abs_pos.mpr hvξ)
  obtain ⟨b,hb,hbcomp,hbs,hbn,hbv⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hU.mem_nhds hvU)
  have bnon : ∀ w, 0 ≤ b w := fun w => (hbn ⟨w,rfl⟩).1
  have bzero : ∀ w, w ∉ U → b w = 0 := by
    intro w hw; by_contra hn; exact hw (hb (subset_closure (Function.mem_support.mpr hn)))
  let f : F n := fun u => b u + b (-(u : E n))
  have hf : ES f := by
    refine ⟨⟨fun w => b w + b (-w), hbs.add (hbs.comp contDiff_id.neg), fun _ => rfl⟩, ?_⟩
    intro u; simp [f, add_comm]
  have hz : ∀ u : S n, (|dot x u| ≤ ε + r ∨ |dot ξ u| ≤ η) → f u = 0 := by
    intro u h
    have hn1 : (u : E n) ∉ U := by
      change ¬ (ε+r < |dot x u| ∧ η < |dot ξ u|)
      rcases h with h | h <;> exact fun e => not_lt_of_ge h (by tauto)
    have hn2 : (-(u : E n)) ∉ U := by
      simpa [U, dot, inner_neg_right] using hn1
    simp [f, bzero u hn1, bzero (-(u : E n)) hn2]
  refine ⟨r, hr, f, hf, ⟨η,hη,fun u hu => hz u (Or.inr hu.le)⟩,
    fun u => add_nonneg (bnon _) (bnon _), ⟨v, ?_⟩, ?_⟩
  · dsimp [f]; rw [hbv]; linarith [bnon (-(v : E n))]
  · intro y hy u hu
    exact hz u (Or.inl (by change |dot y u| < ε at hu; linarith [abs_dot_change x y u]))

-- Rescale the inverse of the bump to have value exactly three at ξ.
theorem local_correction (sd : SurfaceData n) (ri : RubinOdd n)
    (ξ x : S n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ r : ℝ, 0 < r ∧ ∃ f g : F n, ES f ∧ ES g ∧ C g = f ∧ g ξ = 3 ∧
      ∀ y, dist x y < r → ∀ u ∈ Belt ε y, f u = 0 := by
  obtain ⟨r,hr,f,hf,ha,hfn,hfp,hz⟩ := bump_outside ξ x hε hε1
  obtain ⟨g,hg,hCg⟩ := ri.onto f hf
  obtain ⟨a,ha0,he⟩ := ri.off_equator ξ
  have hI := offKernel_pos_integral sd ξ hf.continuous ha hfn hfp
  have hg0 : g ξ ≠ 0 := by rw [he f g hf hg hCg ha]; exact mul_ne_zero ha0 hI.ne'
  let d : ℝ := 3 / g ξ
  refine ⟨r,hr,(fun u => d * f u),(fun u => d * g u), hf.mul_const d,hg.mul_const d,?_,?_,?_⟩
  · rw [C_mul,hCg]
  · dsimp [d]; field_simp
  · intro y hy u hu; simp [hz y hy u hu]

end RZ
