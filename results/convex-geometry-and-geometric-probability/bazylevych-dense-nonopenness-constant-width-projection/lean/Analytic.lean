import LiftBound
import ArcFromJet
namespace Baz
open Set Filter Metric
open scoped Topology InnerProductSpace
variable {E Z F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]

/-- Independently classical support-function regularization by rotational
convolution, then a small Minkowski mixture with the width-d ball. It
preserves the fixed width and yields a strictly positive tangential Hessian. -/
def SmoothDensityPrior (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : Prop :=
  ∀ (d : ℝ), 0<d → ∀ A0 : WB F d, ∀ ε>0,
    ∃ (A : WB F d) (H : F→ℝ), hausdorffDist A.K A0.K<ε ∧ Represents A H ∧
      (∀ x≠0, ContDiffAt ℝ 3 H x) ∧
      ∃ c : ℝ, 0<c ∧ ∀ x : F, ‖x‖=1 → ∀ y : F, ⟪x,y⟫_ℝ=0 →
        c*‖y‖^2≤D2 H x y y

/-- Independently classical general homogeneous support-function criterion.
The Hessian need only be positive semidefinite on tangent directions; a
nonnegative opposite-direction sum ensures convexity across the origin.
This is not a constant-width-specific assumption. -/
def SupportCriterionPrior (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : Prop :=
  ∀ H : F→ℝ, PosHom H → (∀ x≠0, ContDiffAt ℝ 2 H x) →
    (∀ x, 0≤H x+H (-x)) →
    (∀ x : F, ‖x‖=1 → ∀ y : F, ⟪x,y⟫_ℝ=0 → 0≤D2 H x y y) →
    ∃ K : Set F, IsCompact K ∧ K.Nonempty ∧ Convex ℝ K ∧
      ∀ x : F, ∃ p∈K, H x=⟪p,x⟫_ℝ ∧ ∀ q∈K,⟪q,x⟫_ℝ≤H x

/-- Standard real spectral theorem on the orthogonal complement of a unit
vector in E, applied to the compression of an arbitrary symmetric bilinear
form on the Hilbert product E×Z. -/
def CompressedEigenPrior (E Z : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ E] : Prop :=
  ∀ (u : E), ‖u‖=1 → 2≤Module.finrank ℝ E →
  ∀ B : Full E Z→L[ℝ] Full E Z→L[ℝ] ℝ, (∀ x y, B x y=B y x) →
    ∃ v : E, ‖v‖=1 ∧ ⟪u,v⟫_ℝ=0 ∧
      ∀ w : E, ⟪u,w⟫_ℝ=0 → ⟪v,w⟫_ℝ=0 → B (embed v) (embed w)=0

lemma supportCriterion_width (P : SupportCriterionPrior F) {H : F→ℝ} {d : ℝ} (hd : 0<d)
    (hh : PosHom H) (hs : ∀ x≠0, ContDiffAt ℝ 2 H x)
    (hw : ∀ x, H x+H (-x)=d*‖x‖)
    (hc : ∀ x : F, ‖x‖=1 → ∀ y : F, ⟪x,y⟫_ℝ=0 → 0≤D2 H x y y) :
    ∃ A : WB F d, Represents A H := by
  obtain ⟨K,hK,hn,hconv,hrep⟩ := P H hh hs (fun x=>by rw [hw]; positivity) hc
  have hwK : HasWidth K d := by
    intro x hx
    obtain ⟨p,hp,he,hmax⟩ := hrep x
    obtain ⟨q,hq,he',hmax'⟩ := hrep (-x)
    have h1 : Maximizes K x p := ⟨hp,fun z hz=>he ▸ hmax z hz⟩
    have h2 : Maximizes K (-x) q := ⟨hq,fun z hz=>he' ▸ hmax' z hz⟩
    refine ⟨p,q,h1,h2,?_⟩
    rw [inner_sub_left,←he]
    have h := hw x
    rw [he',inner_neg_right,hx,mul_one] at h
    linarith
  exact ⟨ofWidth hd hK hn hconv hwK,hrep⟩

lemma d2_lower {H R : F→ℝ} {x y : F} (hH : ContDiffAt ℝ 2 H x)
    (hR : ContDiffAt ℝ 2 R x) {c ρ : ℝ} (hc : c*‖y‖^2≤D2 H x y y)
    (hr : ‖D2 R x‖≤ρ) (hcr : ρ≤c) :
    0≤D2 (fun z=>H z+R z) x y y := by
  have ha := ((D2 R x).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right hr (norm_nonneg y))
  have hb := ((D2 R x y).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right ha (norm_nonneg y))
  have hbn : -(ρ*‖y‖^2)≤D2 R x y y := by
    rw [Real.norm_eq_abs] at hb
    have he := (neg_abs_le (D2 R x y y))
    linarith
  have hh := mul_le_mul_of_nonneg_right hcr (sq_nonneg ‖y‖)
  rw [d2_add hH hR,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply]
  linarith

/-- Density of the precise normal-arc geometric witness, obtained by an
explicit local derivative perturbation rather than supplied as an input. -/
theorem arc_density
    (PS : SmoothDensityPrior (Full E Z)) (PC : SupportCriterionPrior (Full E Z))
    (PT : TaylorPrior (Full E Z)) (PB : BumpPrior (Full E Z))
    (PE : CompressedEigenPrior E Z)
    (hm : 2≤Module.finrank ℝ E) (hn : 0<Module.finrank ℝ Z)
    {d : ℝ} (hd : 0<d) (A0 : WB (Full E Z) d) {ε : ℝ} (hε : 0<ε) :
    ∃ A : WB (Full E Z) d, hausdorffDist A.K A0.K<ε ∧ Nonempty (ArcData A) := by
  obtain ⟨A1,H,hA1,hH,hHs,c,hc,hHc⟩ := PS d hd A0 (ε/2) (by positivity)
  obtain ⟨u,hu⟩ := unit_exists (E:=E) (by omega)
  obtain ⟨z,hz⟩ := unit_exists (E:=Z) hn
  let U : Full E Z := embed u
  let W : Full E Z := ext z
  have hU : ‖U‖=1 := embed_unit hu
  have hW : ‖W‖=1 := ext_unit hz
  have hUn : U≠0 := by intro h; rw [h,norm_zero] at hU; norm_num at hU
  have h3 := hHs U hUn
  let B := D2 H U
  have hB : ∀ x y, B x y=B y x := h3.isSymmSndFDerivAt (by norm_num [minSmoothness])
  obtain ⟨v,hv,huv,heig⟩ := PE u hu hm B hB
  let V : Full E Z := embed v
  have hV : ‖V‖=1 := embed_unit hv
  let ρ := min (ε/4) (c/36)
  have hρ : 0<ρ := lt_min (by positivity) (by positivity)
  have hρc : 18*ρ≤c := by
    have h := min_le_right (ε/4) (c/36)
    dsimp [ρ]
    linarith
  have hρε : ρ≤ε/4 := min_le_left _ _
  obtain ⟨b,κ,hb,hbsmall,hmix,f,hf,hfj,hf0,hfpatch⟩ := localized_jet PT PB h3 hV hW hρ
  have hz0 : ∀ w, 1≤‖w‖ → f w=0 := by
    intro w hw
    exact hf0 w (by linarith)
  let R := homLift (innerSL ℝ U) U f
  let G := fun x => H x+R x
  have hRhom : PosHom R := homLift_hom (innerSL ℝ U) U f
  have hGhom : PosHom G := by
    intro r hr x
    change H (r • x)+R (r • x)=r*(H x+R x)
    rw [support_hom hH _ hr,hRhom _ hr]
    ring
  have hGs (x : Full E Z) (hx : x≠0) : ContDiffAt ℝ 2 G x :=
    ((hHs x hx).of_le (by norm_num)).add (homLift_smooth hU hf hz0 hx)
  have hGwidth (x : Full E Z) : G x+G (-x)=d*‖x‖ := by
    change H x+R x+(H (-x)+R (-x))=d*‖x‖
    have he : R (-x)=-R x := homLift_odd _ _ _ _
    rw [he]
    linarith [support_width_identity hd hH x]
  have hRj (x : Full E Z) (hx : ‖x‖=1) : JetBound R x ρ (4*ρ) (18*ρ) :=
    homLift_bound hU hf hz0 hρ.le hfj x hx
  have hGc (x : Full E Z) (hx : ‖x‖=1) (y : Full E Z) (hy : ⟪x,y⟫_ℝ=0) :
      0≤D2 G x y y := by
    have hxn : x≠0 := by intro he; rw [he,norm_zero] at hx; norm_num at hx
    exact d2_lower ((hHs x hxn).of_le (by norm_num)) (homLift_smooth hU hf hz0 hxn)
      (hHc x hx y hy) (hRj x hx).second hρc
  obtain ⟨A,hA⟩ := supportCriterion_width PC hd hGhom hGs hGwidth hGc
  have hd1 : hausdorffDist A.K A1.K≤ρ := by
    apply supportHaus_le hd hρ.le A A1 hA hH
    intro x hx
    change |H x+R x-H x|≤ρ
    rw [add_sub_cancel_left]
    exact (hRj x hx).val
  have hclose : hausdorffDist A.K A0.K<ε := by
    have ht := hausdorffDist_triangle (u:=A0.K) (haus_finite A A1)
    linarith
  refine ⟨A,hclose,?_⟩
  apply arc_from_jet hd A hA hu hv huv hz (fderiv ℝ H U) B hB heig (H U) κ b hb hmix
  intro w hw hw'
  change G (U+w)=H U+fderiv ℝ H U w+(1/2:ℝ)*B w w+mixQuad κ V W w
  have hR : R (U+w)=f w := homLift_chart hU f w hw
  change H (U+w)+R (U+w)=_
  rw [hR,hfpatch w hw']
  unfold terr taylor2
  dsimp only [B]
  ring

/-- Full fixed-width statement for every finite-dimensional orthogonal
splitting E⊕Z with dim E≥2 and positive complementary dimension. -/
theorem dense_nonopen
    (PS : SmoothDensityPrior (Full E Z)) (PC : SupportCriterionPrior (Full E Z))
    (PT : TaylorPrior (Full E Z)) (PB : BumpPrior (Full E Z))
    (PE : CompressedEigenPrior E Z)
    (PD : CompletionPrior E) (PR : ReuleauxPrior E)
    (hm : 2≤Module.finrank ℝ E) (hn : 0<Module.finrank ℝ Z)
    {d : ℝ} (hd : 0<d) :
    ∀ A0 : WB (Full E Z) d, ∀ ε>0, ∃ A : WB (Full E Z) d,
      hausdorffDist A.K A0.K<ε ∧ ¬OpenAt A := by
  apply dense_of_arc_density PD PR hd
  intro A0 ε hε
  exact arc_density PS PC PT PB PE hm hn hd A0 hε

end Baz
