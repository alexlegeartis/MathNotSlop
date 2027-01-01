import Moment
open Set Metric MeasureTheory
open scoped ENNReal symmDiff Pointwise RealInnerProductSpace
namespace Steiner
noncomputable section

def cvol (d : ℕ) (R : ℝ) : ℝ := κ d / (8*R)^d
def cdef (d : ℕ) (R : ℝ) : ℝ := (cvol d R / 2)^2/(4*shellConst d)
lemma cvol_pos (d : ℕ) {R : ℝ} (hR : 1≤R) : 0<cvol d R := by
  exact div_pos (κ_pos d) (pow_pos (by linarith) _)
lemma cdef_pos (d : ℕ) {R : ℝ} (hR : 1≤R) : 0<cdef d R := by
  unfold cdef
  exact div_pos (pow_pos (half_pos (cvol_pos d hR)) _) (by linarith [shellConst_pos d])
lemma volume_gap_const {d} (hd : 0<d) {R} (hR : 1≤R) {K L : Body d}
    (hK : Good R K) (hL : Good R L) :
    cvol d R * (dist K L)^d ≤ gap K L := by
  have h := volume_gap hd hR hK hL
  simpa only [cvol,div_pow,div_mul_eq_mul_div,mul_comm (κ d),mul_div_assoc] using h

theorem deficit_lower {d} (hd : 0<d) {R} (hR : 1≤R) {K : Body d}
    (hK : Good R K) : cdef d R * (dist K (B d))^(2*d) ≤ deficit K := by
  have h := volume_gap_const hd hR hK (κ_B_good hR)
  rw [gap_eq_twice hK.2.1] at h
  have h2 : cvol d R/2 * (dist K (B d))^d ≤ vol (outer K) := by
    change _ ≤ vol (car K \ car (B d))
    linarith
  have h3 := pow_le_pow_left₀ (show 0≤cvol d R/2*(dist K (B d))^d by
    exact mul_nonneg (half_pos (cvol_pos d hR)).le (pow_nonneg dist_nonneg _)) h2 2
  have h4 := div_le_div_of_nonneg_right h3 (show 0≤4*shellConst d by linarith [shellConst_pos d])
  calc
    _ = (cvol d R/2 * (dist K (B d))^d)^2/(4*shellConst d) := by
      unfold cdef; rw [mul_pow,← pow_mul,Nat.mul_comm d 2]; ring
    _ ≤ _ := h4.trans (deficit_lower_mass hK)

/-- Exact established CD Lemma 10 (arXiv 1211.1785v1 p21).
No lower estimate or spectral/drift assertion is assumed. -/
def CDVolumeLipschitz (d : ℕ) : Prop :=
  ∀ R : ℝ, 0<R → ∃ A : ℝ, 0<A ∧
    ∀ K L : Body d, (interior (car K)).Nonempty → (interior (car L)).Nonempty →
     car K ⊆ closedBall 0 R → car L ⊆ closedBall 0 R →
     gap K L ≤ A * dist K L

theorem deficit_upper {d} (prior : CDVolumeLipschitz d) {R} (hR : 1≤R) :
    ∃ C : ℝ, 0<C ∧ ∀ K : Body d, Good R K → deficit K ≤ C*dist K (B d) := by
  obtain ⟨A,hA,hAB⟩ := prior R (by linarith)
  refine ⟨R^2*A, mul_pos (pow_pos (by linarith) _) hA,?_⟩
  intro K hK
  have h := hAB K (B d) hK.2.2 (κ_B_good hR).2.2 hK.1 (κ_B_good hR).1
  calc
    _ ≤ R^2*gap K (B d) := deficit_le_gap hR hK
    _ ≤ R^2*(A*dist K (B d)) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

def support {d} (K : Body d) (u : Sphere d) : ℝ :=
  sSup ((fun x : E d => ⟪(u:E d),x⟫) '' car K)

lemma support_attains {d} (K : Body d) (u : Sphere d) :
    ∃ x ∈ car K, support K u = ⟪(u:E d),x⟫ ∧
      ∀ y ∈ car K, ⟪(u:E d),y⟫ ≤ support K u := by
  obtain ⟨x,hx,hmax⟩ := K.isCompact.exists_isMaxOn K.nonempty
    (show ContinuousOn (fun x : E d => ⟪(u:E d),x⟫) (car K) from by fun_prop)
  have he : support K u = ⟪(u:E d),x⟫ := by
    unfold support
    apply IsGreatest.csSup_eq
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro y ⟨z,hz,rfl⟩
    exact hmax hz
  exact ⟨x,hx,he,fun y hy => he.symm ▸ hmax hy⟩

lemma abs_support_le {d} {R} {K : Body d} (hK : Good R K) (u : Sphere d) : |support K u| ≤ R := by
  obtain ⟨x,hx,he,_⟩ := support_attains K u
  rw [he]
  have h := abs_real_inner_le_norm (u:E d) x
  simpa [u.property] using h.trans (by simpa [u.property] using norm_bound hK hx)

lemma support_ball {d} (r : ℝ) (hr : 0≤r) (u : Sphere d) :
    support (ballBody d r hr) u = r := by
  obtain ⟨x,hx,he,hm⟩ := support_attains (ballBody d r hr) u
  have hx' : ‖x‖≤r := by simpa [car_ball,mem_closedBall,dist_zero_right] using hx
  have h1 : support (ballBody d r hr) u ≤ r := by
    rw [he]
    have h := (le_abs_self ⟪(u:E d),x⟫).trans (abs_real_inner_le_norm _ _)
    simpa [u.property] using h.trans (by simpa [u.property] using hx')
  have hy : r•(u:E d) ∈ car (ballBody d r hr) := by
    rw [car_ball,mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg hr,u.property,mul_one]
  have h2 := hm _ hy
  simp [real_inner_smul_right,real_inner_self_eq_norm_sq,u.property] at h2
  exact le_antisymm h1 h2

lemma support_B {d} (u : Sphere d) : support (B d) u = 1 := support_ball 1 zero_le_one u

/-- CD Lemma 8, and Gruber's support halfspace representation cited on
CD p4. The supremum norm is represented by its upper-bound equivalence,
valid also at radius zero. -/
structure CDSupport (d : ℕ) : Prop where
  dist_bound : ∀ K L : Body d, (interior (car K)).Nonempty → (interior (car L)).Nonempty →
    ∀ b : ℝ, 0≤b → (dist K L ≤ b ↔ ∀ u : Sphere d, |support K u-support L u|≤b)
  subset_of_le : ∀ K L : Body d, (interior (car K)).Nonempty → (interior (car L)).Nonempty →
    (∀ u : Sphere d, support K u ≤ support L u) → car K ⊆ car L

lemma support_lipschitz {d} {R} {K : Body d} (hK : Good R K) (u v : Sphere d) :
    |support K u-support K v|≤R*dist u v := by
  obtain ⟨x,hx,hxu,hmu⟩ := support_attains K u
  obtain ⟨y,hy,hyv,hmv⟩ := support_attains K v
  have h1 : support K u-support K v≤R*dist u v := calc
    _ ≤ ⟪(u:E d),x⟫-⟪(v:E d),x⟫ := by rw [hxu]; linarith [hmv x hx]
    _ = ⟪(u:E d)-(v:E d),x⟫ := by rw [inner_sub_left]
    _ ≤ ‖(u:E d)-(v:E d)‖*‖x‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ _ := by
      change _ ≤ R*dist (u:E d) (v:E d)
      rw [dist_eq_norm,mul_comm R]
      exact mul_le_mul_of_nonneg_left (norm_bound hK hx) (norm_nonneg _)
  have h2 : support K v-support K u≤R*dist u v := calc
    _ ≤ ⟪(v:E d),y⟫-⟪(u:E d),y⟫ := by rw [hyv]; linarith [hmu y hy]
    _ = ⟪(v:E d)-(u:E d),y⟫ := by rw [inner_sub_left]
    _ ≤ ‖(v:E d)-(u:E d)‖*‖y‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ _ := by
      change _ ≤ R*dist (u:E d) (v:E d)
      rw [dist_comm,dist_eq_norm,mul_comm R]
      exact mul_le_mul_of_nonneg_left (norm_bound hK hy) (norm_nonneg _)
  exact abs_le.mpr ⟨by linarith, h1⟩

lemma support_reflect {d} (K : Body d) (u v : Sphere d) :
    support (reflectBody u K) v = support K ⟨reflect u v,((reflect u).norm_map _).trans v.property⟩ := by
  let w : Sphere d := ⟨reflect u v, ((reflect u).norm_map _).trans v.property⟩
  have he (x : E d) : ⟪(v:E d),reflect u x⟫ = ⟪(w:E d),x⟫ := by
    change ⟪(v:E d),reflect u x⟫ = ⟪reflect u v,x⟫
    conv_lhs => rw [← reflect_inv u (v:E d), (reflect u).inner_map_map]

  unfold support
  rw [reflect_car, image_image]
  congr 1
  apply image_congr
  intro x hx
  exact he x

end
end Steiner
