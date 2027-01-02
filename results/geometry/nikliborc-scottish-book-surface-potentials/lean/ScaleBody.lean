import Shape
open Set Metric Real
open scoped Pointwise
noncomputable section
namespace NP
theorem good_dilate {K : Set V} (hK : GoodBody K) {s : ℝ} (hs : 0 < s) :
    GoodBody (dilate s K) := by
  let e : V ≃ₜ V :=
    { toFun := fun x => s • x
      invFun := fun x => s⁻¹ • x
      left_inv := fun x => inv_smul_smul₀ hs.ne' x
      right_inv := fun x => smul_inv_smul₀ hs.ne' x
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let L : V →L[ℝ] V := s⁻¹ • ContinuousLinearMap.id ℝ V
  have hL (x : V) : L x = s⁻¹ • x := rfl
  have heq : dilate s K = e '' K := rfl
  have heq' : dilate s K = s • K := by rw [← Set.image_smul]; rfl
  have hmem {z : V} : z ∈ dilate s K ↔ L z ∈ K := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa [hL,inv_smul_smul₀ hs.ne'] using hy
    · intro hz
      exact ⟨L z,hz,by change s • L z = z; rw [hL,smul_inv_smul₀ hs.ne']⟩
  have hc : IsCompact (dilate s K) := by rw [heq]; exact hK.1.image e.continuous
  have hi : (interior (dilate s K)).Nonempty := by
    rw [heq,← e.image_interior]
    exact hK.2.1.image e
  have hstr : StrictConvex ℝ (dilate s K) := heq' ▸ hK.2.2.1.smul s
  refine ⟨hc,hi,hstr,?_⟩
  intro x hx
  rw [heq,← e.image_frontier] at hx
  obtain ⟨y,hy,hxy⟩ := hx
  have hxy' : L x = y := by rw [← hxy]; exact e.left_inv y
  obtain ⟨U,hU,hyU,F,hF,hFy,hFder,⟨m,hm,hmF⟩,hmodel⟩ := hK.2.2.2 y hy
  let U' := L ⁻¹' U
  have hU' : IsOpen U' := hU.preimage L.continuous
  have hxU : x ∈ U' := by change L x ∈ U; rwa [hxy']
  have hFF : ContDiffOn ℝ (⊤ : ℕ∞) (F ∘ L) U' :=
    hF.comp L.contDiff.contDiffOn (fun _ hx => hx)
  have hFD : DifferentiableAt ℝ F (L x) := by
    rw [hxy']
    exact (hF.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)
  have hcomp := fderiv_comp x hFD L.differentiableAt
  have hFD' : fderiv ℝ (F ∘ L) x ≠ 0 := by
    intro he
    apply hFder
    rw [hcomp] at he
    ext v
    have hh := DFunLike.congr_fun he (s • v)
    rw [L.fderiv] at hh
    change fderiv ℝ F (L x) (L (s • v)) = 0 at hh
    rwa [hxy',hL,inv_smul_smul₀ hs.ne'] at hh
  refine ⟨U',hU',hxU,F ∘ L,hFF,by simpa [Function.comp_def,hxy'] using hFy,hFD',
    ⟨m*s⁻¹^2,by positivity,?_⟩,?_⟩
  · have hcv : Convex ℝ U' := hmF.1.linear_preimage L.toLinearMap
    refine ⟨hcv,?_⟩
    intro a ha b hb α β hα hβ hab
    have hh := hmF.2 ha hb hα hβ hab
    simp only [Function.comp_apply, map_add, map_smul] at *
    have hnorm : ‖L a - L b‖ = s⁻¹ * ‖a-b‖ := by
      rw [← map_sub,hL,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
    rw [hnorm] at hh
    simp only [smul_eq_mul] at hh ⊢
    convert hh using 1 <;> ring
  · ext z
    constructor
    · rintro ⟨hz,hzu⟩
      have hh : L z ∈ K ∩ U := ⟨hmem.mp hz,hzu⟩
      rw [hmodel] at hh
      exact ⟨hzu,hh.2⟩
    · rintro ⟨hzu,hfz⟩
      have hh : L z ∈ K ∩ U := by rw [hmodel]; exact ⟨hzu,hfz⟩
      exact ⟨hmem.mpr hh.1,hzu⟩
end NP
