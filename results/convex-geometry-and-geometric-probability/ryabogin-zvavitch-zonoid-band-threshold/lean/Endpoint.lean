import Faces

noncomputable section
open Set Metric MeasureTheory
open scoped RealInnerProductSpace
namespace RZ
variable {n : ℕ}

def poleTwo (hn : 2 ≤ n) : S n :=
  ⟨EuclideanSpace.single ⟨1,by omega⟩ (1 : ℝ),by simp⟩

theorem poles_orth (hn : 2 ≤ n) : dot (pole (by omega : 0 < n)) (poleTwo hn) = 0 := by
  simp [dot,pole,poleTwo,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply, Fin.ext_iff]

-- Density of the open width-one belt about the first coordinate direction.
theorem dense_width_one (hn : 2 ≤ n) : Dense (Belt 1 (pole (by omega : 0 < n))) := by
  let x := pole (by omega : 0 < n)
  let q := poleTwo hn
  have hq : dot x q = 0 := poles_orth hn
  apply Metric.dense_iff.mpr
  intro u r hr
  by_cases hu : u ∈ Belt 1 x
  · exact ⟨u,mem_ball_self hr,hu⟩
  · have H : |dot x u| = 1 := le_antisymm (abs_dot_le x u) (le_of_not_gt hu)
    have hpol : u = x ∨ u = -x := by
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp H with H | H
      · left; exact ((dot_eq_one x u).mp H).symm
      · right; rw [dot_comm] at H; exact (dot_eq_neg_one u x).mp H
    have ho : dot u q = 0 := by rcases hpol with h|h <;> simpa [h] using hq
    let t : ℝ := r / 4
    have ht : 0 < t := by dsimp [t]; positivity
    let w : E n := (u : E n) + t • (q : E n)
    have hnorm : ‖w‖ ^ 2 = 1 + t^2 := by
      rw [show w = (u : E n) + t • (q : E n) from rfl, norm_add_sq_real,real_inner_smul_right]
      have hz : ⟪(u : E n),(q : E n)⟫ = 0 := ho
      simp [hz,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    have h1 : 1 < ‖w‖ := by nlinarith [norm_nonneg w,sq_pos_of_pos ht]
    have hw : w ≠ 0 := by intro h; rw [h,norm_zero] at h1; linarith
    let z := normalize w hw
    have hdiff : ‖w-(u : E n)‖ = t := by
      have he : w-(u : E n) = t • (q : E n) := by dsimp [w]; abel
      simp [he,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    refine ⟨z,?_,?_⟩
    · have hdist := normalize_close w hw u
      rw [hdiff] at hdist
      exact lt_of_le_of_lt hdist (by dsimp [t]; linarith)
    · change |dot x z| < 1
      have he : dot x z = ‖w‖⁻¹ * dot x u := by
        simp [dot,z,w,real_inner_smul_right,inner_add_right, show ⟪(x : E n),(q : E n)⟫ = 0 from hq]
      rw [he,abs_mul,abs_of_pos (inv_pos.mpr (by linarith : 0 < ‖w‖)),H,mul_one]
      exact inv_lt_one_of_one_lt₀ h1

-- A finite generating measure has a continuous cosine support function.
theorem continuous_cosMeasure (μ : Measure (S n)) (hμ : IsFiniteMeasure μ) : Continuous (cosMeasure μ) := by
  letI : IsFiniteMeasure μ := hμ
  refine (LipschitzWith.of_dist_le_mul (K := (μ univ).toNNReal) ?_).continuous
  intro u v
  have hi (x : S n) : Integrable (fun w : S n => |dot x w|) μ :=
    (continuous_dot x).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbound : ∀ w : S n, abs (abs (dot u w) - abs (dot v w)) ≤ dist u v := by
    intro w; rw [abs_le]; constructor
    · have H := abs_dot_change v u w; rw [dist_comm] at H; linarith
    · linarith [abs_dot_change u v w]
  change |cosMeasure μ u - cosMeasure μ v| ≤ _
  unfold cosMeasure
  rw [← integral_sub (hi u) (hi v)]
  calc
    _ ≤ ∫ w, abs (abs (dot u w) - abs (dot v w)) ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : S n, dist u v ∂μ := integral_mono ((hi u).sub (hi v)).abs (integrable_const _) hbound
    _ = _ := by simp [integral_const, Measure.real, smul_eq_mul, ENNReal.coe_toNNReal_eq_toReal]

theorem Zonoid.continuous {h : F n} (hz : Zonoid h) : Continuous h := by
  obtain ⟨μ,hμ,he⟩ := hz
  rw [← he]; exact continuous_cosMeasure μ hμ

-- The exact endpoint does not require the odd dimension, smoothness,
-- or other hypotheses used by the counterexample construction.
theorem width_one (hn : 2 ≤ n) {h : F n} (hc : Continuous h)
    (hloc : ∀ x : S n, ∃ k : F n, Zonoid k ∧ ∀ u ∈ Belt 1 x, h u = k u) : Zonoid h := by
  obtain ⟨k,hk,he⟩ := hloc (pole (by omega))
  have hEq : h = k := Continuous.ext_on (dense_width_one hn) hc hk.continuous he
  rwa [hEq]

theorem width_one_faces (hn : 2 ≤ n) {h : F n} (hc : Continuous h) (hs : IsSupport h)
    (hloc : ∀ x : S n, ∃ k : F n, Zonoid k ∧ ∀ u ∈ Belt 1 x, Face h u = Face k u) : Zonoid h := by
  apply width_one hn hc
  intro x; obtain ⟨k,hk,he⟩ := hloc x
  exact ⟨k,hk,fun u hu => support_eq_of_face_eq hs (he u hu)⟩

-- Known qualitative even-dimensional theorem of Panina / Goodey–Weil:
-- the neighborhood is allowed to depend on its equator.
def EvenWeil (n : ℕ) : Prop := ∀ h : F n, Continuous h → Even h → Body h →
  (∀ x : S n, ∃ U : Set (S n), IsOpen U ∧ {u | dot x u = 0} ⊆ U ∧
    ∃ k : F n, Zonoid k ∧ Body k ∧ ∀ u ∈ U, Face h u = Face k u) → Zonoid h

theorem even_any_width (ew : EvenWeil n) {h : F n} (hc : Continuous h) (he : Even h) (hb : Body h)
    {ε : ℝ} (hε : 0 < ε) (hloc : ∀ x : S n, ∃ k : F n, Zonoid k ∧ Body k ∧
      ∀ u ∈ Belt ε x, Face h u = Face k u) : Zonoid h := by
  apply ew h hc he hb
  intro x
  refine ⟨Belt ε x,isOpen_Belt ε x,?_,hloc x⟩
  intro u hu; change dot x u = 0 at hu; change |dot x u| < ε; simpa [hu] using hε

end RZ
