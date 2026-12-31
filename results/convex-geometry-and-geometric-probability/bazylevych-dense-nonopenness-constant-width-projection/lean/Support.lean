import NonOpen
namespace Baz
open Set Metric
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Actual homogeneous support function, specified by its attained maximum. -/
def Represents {d : ℝ} (A : WB E d) (H : E→ℝ) : Prop :=
  ∀ x : E, ∃ p∈A.K, H x=⟪p,x⟫_ℝ ∧ ∀ q∈A.K,⟪q,x⟫_ℝ≤H x

lemma support_lower {d : ℝ} {A : WB E d} {H : E→ℝ} (h : Represents A H)
    (x : E) {q : E} (hq : q∈A.K) : ⟪q,x⟫_ℝ≤H x := by
  obtain ⟨p,hp,he,hmax⟩ := h x
  exact hmax q hq

lemma support_eq_of_max {d : ℝ} {A : WB E d} {H : E→ℝ} (h : Represents A H)
    {u p : E} (hp : Maximizes A.K u p) : H u=⟪p,u⟫_ℝ := by
  obtain ⟨q,hq,he,hmax⟩ := h u
  exact le_antisymm (he ▸ hp.2 q hq) (hmax _ hp.1)

lemma support_eq_plus {d : ℝ} (hd : 0<d) {A : WB E d} {H : E→ℝ}
    (h : Represents A H) (u : E) (hu : ‖u‖=1) :
    H u=⟪plus A u hu,u⟫_ℝ :=
  support_eq_of_max h (plus_max hd A u hu)

def PosHom (H : E→ℝ) : Prop := ∀ r≥(0:ℝ),∀ x : E,H (r • x)=r*H x

lemma support_hom {d : ℝ} {A : WB E d} {H : E→ℝ} (h : Represents A H) : PosHom H := by
  intro r hr x
  obtain ⟨p,hp,he,hmax⟩ := h x
  obtain ⟨q,hq,hqeq,hqmax⟩ := h (r • x)
  apply le_antisymm
  · rw [hqeq,real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (hmax q hq) hr
  · have hh := hqmax p hp
    rwa [real_inner_smul_right,←he] at hh

lemma support_eq_scaled {d : ℝ} (hd : 0<d) {A : WB E d} {H : E→ℝ}
    (h : Represents A H) (u : E) (hu : ‖u‖=1) {r : ℝ} (hr : 0≤r) :
    H (r • u)=⟪plus A u hu,r • u⟫_ℝ := by
  rw [support_hom h r hr u,support_eq_plus hd h u hu,real_inner_smul_right]

lemma support_width_identity {d : ℝ} (hd : 0<d) {A : WB E d} {H : E→ℝ}
    (h : Represents A H) (x : E) : H x+H (-x)=d*‖x‖ := by
  by_cases hx : x=0
  · obtain ⟨p,hp,he,_⟩ := h 0
    simp [hx,he]
  let u := ‖x‖⁻¹ • x
  have hn := norm_pos_iff.mpr hx
  have hu : ‖u‖=1 := by simp [u,norm_smul,hn.ne']
  have he : x=‖x‖ • u := by dsimp [u]; rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
  have hen : -x=‖x‖ • (-u) := by simpa only [smul_neg] using congrArg Neg.neg he
  have hh : ⟪plus A u hu,u⟫_ℝ-⟪plus A (-u) (by simpa using hu),u⟫_ℝ=d := by
    rw [←inner_sub_left,antipode hd A u hu,real_inner_smul_left,real_inner_self_eq_norm_sq,hu]
    ring
  calc
    H x+H (-x) = H (‖x‖ • u)+H (‖x‖ • (-u)) := congrArg₂ (·+·) (congrArg H he) (congrArg H hen)
    _ = ‖x‖ * (⟪plus A u hu,u⟫_ℝ-⟪plus A (-u) (by simpa using hu),u⟫_ℝ) := by
      rw [support_hom h _ (norm_nonneg x),support_hom h _ (norm_nonneg x),
        support_eq_plus hd h u hu,support_eq_plus hd h (-u) (by simpa using hu),inner_neg_right]
      ring
    _ = _ := by rw [hh]; ring

/-- Uniform support error bounds the true Hausdorff distance, directly from
the convex nearest-point variational inequality above. -/
lemma supportHaus_le {d η : ℝ} (hd : 0<d) (hη : 0≤η) (A B : WB E d)
    {H G : E→ℝ} (hH : Represents A H) (hG : Represents B G)
    (herr : ∀u : E, ‖u‖=1 → |H u-G u|≤η) :
    hausdorffDist A.K B.K≤η := by
  have one_side : ∀ {A B : WB E d} {H G : E→ℝ}, Represents A H → Represents B G →
      (∀ u : E, ‖u‖=1 → H u-G u≤η) → ∀x∈A.K, ∃ y∈B.K,dist x y≤η := by
    intro A B H G hH hG he x hx
    obtain ⟨y,hy,hyinf⟩ := B.compact.exists_infDist_eq_dist B.nonempty x
    refine ⟨y,hy,?_⟩
    by_cases hxy : x=y
    · simp [hxy,hη]
    have hn : 0<‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    let u := ‖x-y‖⁻¹ • (x-y)
    have hmin : ∀ z∈B.K, dist x y≤dist x z := by intro z hz; rw [←hyinf]; exact infDist_le_dist_of_mem hz
    obtain ⟨hu,hymax⟩ := nearest_is_support B hy hxy hmin
    change ‖u‖=1 at hu
    change Maximizes B.K u y at hymax
    have hg := support_eq_of_max hG hymax
    have hh := support_lower hH u hx
    have hdxy : dist x y=⟪x-y,u⟫_ℝ := by
      rw [dist_eq_norm,show u=‖x-y‖⁻¹ • (x-y) by rfl,real_inner_smul_right,real_inner_self_eq_norm_sq]
      field_simp [hn.ne']
    rw [hdxy,inner_sub_left,←hg]
    exact (sub_le_sub_right hh _).trans (he u hu)
  apply hausdorffDist_le_of_mem_dist hη
  · exact one_side hH hG (fun u hu => (le_abs_self _).trans (herr u hu))
  · exact one_side hG hH (fun u hu => by
      have hh := (abs_le.mp (herr u hu)).1
      linarith)

end Baz
