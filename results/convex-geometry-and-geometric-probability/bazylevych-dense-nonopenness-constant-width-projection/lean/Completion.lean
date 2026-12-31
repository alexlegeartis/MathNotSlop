import Nearest
namespace Baz
open Set Metric
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Classical Euclidean diameter-completion theorem (Pál–Lebesgue;
Eggleston): every set having diameter d embeds in a compact convex
constant-width body of that same diameter. Typed external prior, not
the source-specific approximation lemma. -/
def CompletionPrior (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ d : ℝ, 0<d → ∀ U : Set E,
    (∀ x∈U,∀ y∈U,dist x y≤d) →
    (∃ x∈U,∃ y∈U,dist x y=d) →
    ∃ B : WB E d, U⊆B.K

noncomputable def shrink (c : E) (δ : ℝ) (x : E) : E := (1-δ) • x+δ • c

lemma shrink_move (c x : E) {δ : ℝ} (hδ : 0≤δ) :
    dist (shrink c δ x) x = δ*dist x c := by
  rw [dist_eq_norm,dist_eq_norm]
  have he : shrink c δ x-x=δ • (c-x) := by unfold shrink; module
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hδ,norm_sub_rev]

lemma shrink_dist (c x y : E) {δ : ℝ} (hδ : δ≤1) :
    dist (shrink c δ x) (shrink c δ y)=(1-δ)*dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  have he : shrink c δ x-shrink c δ y=(1-δ) • (x-y) := by unfold shrink; module
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤1-δ)]

lemma mixed_bound {d δ η : ℝ} (hd : 0<d) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hη : η≤δ*d/10) (C : WB E d) (c : E)
    (hradius : ∀ p∈C.K, dist p c≤(9/10:ℝ)*d)
    {q p y : E} (hp : p∈C.K) (hy : y∈C.K) (hqp : dist q p≤η) :
    dist q (shrink c δ y)≤d := by
  rw [dist_eq_norm] at hqp ⊢
  have he : q-shrink c δ y=(q-p)+(1-δ) • (p-y)+δ • (p-c) := by
    unfold shrink
    module
  rw [he]
  have h1 := norm_add_le ((q-p)+(1-δ) • (p-y)) (δ • (p-c))
  have h2 := norm_add_le (q-p) ((1-δ) • (p-y))
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hδ] at h1
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤1-δ)] at h2
  have h3 := C.bound p hp y hy
  have h4 := hradius p hp
  rw [dist_eq_norm] at h3 h4
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0≤1-δ by linarith)
  have h6 := mul_le_mul_of_nonneg_left h4 hδ
  linarith

/-- A completion containing the shrunken body remains close to the old body.
The reverse Hausdorff inequality is obtained by the nearest supporting point
and the antipodal diameter vector. -/
lemma completion_haus_bound {d δ : ℝ} (hd : 0<d) (hδ : 0≤δ)
    (C B : WB E d) (c : E)
    (hradius : ∀ p∈C.K, dist p c≤d)
    (hsub : shrink c δ '' C.K ⊆ B.K) :
    hausdorffDist B.K C.K ≤ δ*d := by
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · intro x hx
    obtain ⟨p,hp,he⟩ := C.compact.exists_infDist_eq_dist C.nonempty x
    refine ⟨p,hp,?_⟩
    by_cases hxp : x=p
    · simp [hxp]
      positivity
    have hmin : ∀ y∈C.K,dist x p≤dist x y := by
      intro y hy
      rw [←he]
      exact infDist_le_dist_of_mem hy
    let u : E := ‖x-p‖⁻¹ • (x-p)
    obtain ⟨hu,hm⟩ := nearest_is_support C hp hxp hmin
    change ‖u‖=1 at hu
    change Maximizes C.K u p at hm
    have hpeq := max_unique hd C u hu hm
    let y := plus C (-u) (by simpa using hu)
    have hy : y∈C.K := (plus_max hd C (-u) (by simpa using hu)).1
    have hpy : p-y=d • u := by rw [hpeq]; exact antipode hd C u hu
    have hn : 0<‖x-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxp)
    have hxu : x-p=‖x-p‖ • u := by
      dsimp [u]; rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
    have hxy : x-y=(‖x-p‖+d) • u := by
      rw [add_smul,←hxu,←hpy]; abel
    have hdist : dist x y=dist x p+d := by
      rw [dist_eq_norm,dist_eq_norm,hxy,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0≤‖x-p‖+d),hu,mul_one]
    have hys : shrink c δ y∈B.K := hsub (mem_image_of_mem _ hy)
    have h1 := B.bound x hx _ hys
    have h2 := dist_triangle x (shrink c δ y) y
    rw [shrink_move c y hδ,hdist] at h2
    have h3 := mul_le_mul_of_nonneg_left (hradius y hy) hδ
    linarith
  · intro x hx
    refine ⟨shrink c δ x,hsub (mem_image_of_mem _ hx),?_⟩
    rw [dist_comm,shrink_move c x hδ]
    exact mul_le_mul_of_nonneg_left (hradius x hx) hδ

/-- Complete a near diameter-d set while keeping Hausdorff control. -/
theorem complete_near (P : CompletionPrior E) {d δ η : ℝ}
    (hd : 0<d) (hδ : 0≤δ) (hδ1 : δ≤1) (hη : η≤δ*d/10)
    (C : WB E d) (u : E) (hu : ‖u‖=1) (F : Set E)
    (hF : ∀ x∈F, ∃ p∈C.K,dist x p≤η)
    (hdiam : ∀ x∈F,∀ y∈F,dist x y≤d)
    (hpair : ∃ x∈F,∃ y∈F,dist x y=d) :
    ∃ B : WB E d, F⊆B.K ∧ hausdorffDist B.K C.K≤δ*d := by
  obtain ⟨a,ha,b,hb,hab⟩ := C.antipodal u hu
  have hdist : dist a b=d := by
    rw [dist_eq_norm,hab,norm_smul,Real.norm_eq_abs,abs_of_pos hd,hu,mul_one]
  let c : E := (1/2:ℝ) • (a+b)
  have hrad : ∀ x∈C.K,dist x c≤(9/10:ℝ)*d := midpoint_radius hd C ha hb hdist
  let U := shrink c δ '' C.K ∪ F
  have hbound : ∀ x∈U,∀ y∈U,dist x y≤d := by
    intro x hx y hy
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · obtain ⟨p,hp,rfl⟩ := hx
      obtain ⟨q,hq,rfl⟩ := hy
      rw [shrink_dist c p q hδ1]
      have h := mul_le_mul_of_nonneg_left (C.bound p hp q hq) (show 0≤1-δ by linarith)
      nlinarith
    · obtain ⟨p,hp,rfl⟩ := hx
      obtain ⟨q,hq,he⟩ := hF y hy
      rw [dist_comm]
      exact mixed_bound hd hδ hδ1 hη C c hrad hq hp he
    · obtain ⟨p,hp,rfl⟩ := hy
      obtain ⟨q,hq,he⟩ := hF x hx
      exact mixed_bound hd hδ hδ1 hη C c hrad hq hp he
    · exact hdiam x hx y hy
  obtain ⟨x,hx,y,hy,he⟩ := hpair
  obtain ⟨B,hB⟩ := P d hd U hbound ⟨x,Or.inr hx,y,Or.inr hy,he⟩
  refine ⟨B,fun x hx=>hB (Or.inr hx),completion_haus_bound hd hδ C B c ?_ (fun x hx=>hB (Or.inl hx))⟩
  intro p hp
  have h := hrad p hp
  linarith

end Baz
