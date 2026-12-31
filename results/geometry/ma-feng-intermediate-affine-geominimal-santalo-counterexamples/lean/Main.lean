import MixedVolume
noncomputable section
namespace MF
open MeasureTheory Set Filter Finset Polynomial
open scoped Topology BigOperators

-- Only previously established general facts are explicit parameters. The
-- statements below derive the conjecture failures, not assume them.
structure KnownInputs : Prop where
  taylor : TaylorRpow
  sphericalExistence : StandardSphereExistence
  frames : FrameExistence
  sylvester : SylvesterRankTwo
  supportRegularity : SupportRegularity
  areaFormula : MixedAreaFormula
  comparison : SourceComparison
  monotonicity : ∀ d (μ : Measure (sphere d)), IsProbabilityMeasure μ →
    SphericalProbability d μ → RotationalInvariant μ → AffineMonotonicity (μ:=μ)

def polarRadius {d : ℕ} (S : Set (V d)) (u : sphere d) : ℝ :=
  sSup {r : ℝ | 0≤r ∧ r•u.1∈Polar S}
theorem polarRadius_eq {d : ℕ} {S : Set (V d)} {H : sphere d→ℝ}
    (h : IsSupportOf S H) (u : sphere d) (hu : 0<H u) : polarRadius S u=1/H u := by
  let R : Set ℝ := {r : ℝ | 0≤r ∧ r•u.1∈Polar S}
  have he : ∀ x∈R,x≤1/H u := fun x hx=>(polar_radial h u hu hx.1).1 hx.2
  have hp : 0≤1/H u := by positivity
  have hm : 1/H u∈R := ⟨hp,(polar_radial h u hu hp).2 le_rfl⟩
  exact le_antisymm (csSup_le ⟨_,hm⟩ he) (le_csSup ⟨_,he⟩ hm)
def WdualGeom {d : ℕ} (μ : Measure (sphere d)) (m : ℝ) (S : Set (V d)) : ℝ :=
  κ d*E μ (fun u=>(polarRadius S u)^m)
theorem Wdual_ident {d : ℕ} (μ : Measure (sphere d)) {S : Set (V d)} {H : sphere d→ℝ}
    (h : IsSupportOf S H) (hH : PosBound H) (m : ℝ) :
    WdualGeom μ m S=rawDual μ (κ d) m H := by
  unfold WdualGeom rawDual dualfun
  congr 1
  unfold E
  congr 1
  funext u
  obtain ⟨_,l,b,hl,hb⟩:=hH
  have hp := hl.trans_le (hb u).1
  change polarRadius S u^m=H u^(-m)
  rw [polarRadius_eq h u hp,one_div,Real.inv_rpow hp.le,Real.rpow_neg hp.le]

def Kidx (d i : ℕ) := d+1-i
def Midx (d i : ℕ) : ℝ := (d+2:ℝ)-(i:ℝ)
theorem idx_m (d i : ℕ) (hi : i ≤ d+1) : m (Kidx d i)=Midx d i := by
  unfold m Kidx Midx
  rw [Nat.cast_sub hi]; push_cast; ring

-- The three original unnormalized assertions at every positive index.
-- Source powers n-i and n+p-i are written m and m+p here. Wgeom is actual
-- polarized Lebesgue volume; WdualGeom the radial dual integral of its polar.
def LiteralFailures {d : ℕ} (μ : Measure (sphere d)) (S : Set (V d)) (H D : sphere d→ℝ) (i : ℕ) : Prop :=
  let n : ℝ := d+2
  let m := Midx d i
  let k := Kidx d i
  (κ d)^2<Wgeom k S*WdualGeom μ m S ∧
  ∀ p : ℝ,1≤p →
    (i=d+1 ∧ p=1 → rawA μ n (κ d) m p H D=n*κ d ∧ rawG μ n (κ d) m p H D=n*κ d) ∧
    (¬(i=d+1 ∧ p=1) →
      n^(m+p)*(κ d)^(2*p)*(Wgeom k S)^(m-p)<(rawA μ n (κ d) m p H D)^(m+p) ∧
      n^m*(κ d)^p*(Wgeom k S)^(m-p)<(rawG μ n (κ d) m p H D)^m)

theorem literal_failures (known : KnownInputs) {d : ℕ} {μ : Measure (sphere d)}
    [IsProbabilityMeasure μ] (inv : RotationalInvariant μ) {S : Set (V d)} {H D : sphere d→ℝ}
    {Q : sphere d→V d→V d→ℝ} (model : SmoothModel S H Q) (hH : PosBound H)
    {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ d+1)
    (cert : DensityCertificate Q (Kidx d i) D) (viol : Violations μ H D (Kidx d i)) :
    LiteralFailures μ S H D i := by
  have hk : Kidx d i ≤ d+1 := by unfold Kidx; omega
  have hW:=Wgeom_ident known.areaFormula inv model hk cert
  have hD:=Wdual_ident μ model.support hH (Midx d i)
  have he:=idx_m d i hi'
  have hn : (0:ℝ)<d+2 := by positivity
  have hκ:=κ_pos d
  have hki : Kidx d i=0 ↔ i=d+1 := by unfold Kidx; omega
  unfold LiteralFailures
  dsimp only
  rw [hW,hD,←he]
  refine ⟨unnormalize_S hκ viol.2.1,fun p hp=>?_⟩
  obtain ⟨hv0,hv1⟩:=viol.2.2 p hp
  constructor
  · intro h
    obtain ⟨h0,h1⟩:=hv0 ⟨hki.2 h.1,h.2⟩
    unfold rawA rawG
    rw [h0,h1,mul_one]
    exact ⟨rfl,rfl⟩
  · intro h
    have hh := hv1 (fun h0=>h ⟨hki.1 h0.1,h0.2⟩)
    exact ⟨unnormalize_A hH viol.1 hn hκ hh.1,unnormalize_G known.supportRegularity hH viol.1 hn hκ hh.2⟩

-- The precise full main result: in each actual dimension at least two,
-- all sufficiently small positive epsilon work simultaneously for all
-- positive i and all real p>=1.  Non-ball equality exceptions included.
theorem ma_feng_positive_indices (known : KnownInputs) (d : ℕ) :
    ∃ μ : Measure (sphere d), IsProbabilityMeasure μ ∧ SphericalProbability d μ ∧ RotationalInvariant μ ∧
    ∃ δ>0, ∀ e,0 < e → e < δ →  |e|<1/3 ∧
      SmoothModel (K d e) (supp e) (tensorBil e) ∧
      CentroidZero (K d e) ∧ (∀ x∈K d e, -x∈K d e) ∧ ¬ BallSupport (supp (d:=d) e) ∧
      (∀ x∈K d 0,∃ y∈K d e,norm2 (x-y)≤e^2) ∧
      (∀ x∈K d e,∃ y∈K d 0,norm2 (x-y)≤e^2) ∧
      ∀ i : ℕ,1 ≤ i→i ≤ d+1→
        let D := F (d+1) (Kidx d i) f g e
        DensityCertificate (tensorBil (d:=d) e) (Kidx d i) D ∧ Continuous D ∧ PosBound D ∧
        LiteralFailures μ (K d e) (supp e) D i := by
  obtain ⟨μ,hprob,sp,inv⟩:=known.sphericalExistence d
  letI : IsProbabilityMeasure μ:=hprob
  have mon:=known.monotonicity d μ hprob sp inv
  obtain ⟨δ,hδ,hr⟩:=uniform_violations known.taylor known.supportRegularity known.comparison known.sylvester sp mon
  refine ⟨μ,hprob,sp,inv,min δ (1/3),lt_min hδ (by norm_num),?_⟩
  intro e he hes
  have hh:=hr e he (lt_min_iff.mp hes).1
  have hb : |e|<1/3 := by rw [abs_of_pos he]; exact (lt_min_iff.mp hes).2
  have model:=harmonic_model (d:=d) hb
  have close:=near_ball_distance (d:=d) hb
  refine ⟨hb,model,K_centroid e,fun x hx=>K_symm hx,supp_not_ball he.ne',close.1,close.2,?_⟩
  intro i hi hi'
  have hk : Kidx d i<d+1 := by unfold Kidx; omega
  have hv := (hh.2.2.2.2 (Kidx d i) hk).1
  have cert:=harmonic_density known.sylvester d (Kidx d i) hk e
  exact ⟨cert,F_cont _ _ _,hv.1,literal_failures known inv model (supp_pos hb) hi hi' cert hv⟩

-- The original printed i=0 uncentered affine assertion separately fails
-- for a translated unit ball and every p>1, with exact geometric volume.
theorem literal_i0_uncentered (known : KnownInputs) (d : ℕ) {e : ℝ} (he : 0 < |e|) (he' : |e|<1) :
    ∃ μ : Measure (sphere d), IsProbabilityMeasure μ ∧ SphericalProbability d μ ∧ RotationalInvariant μ ∧
      SmoothModel (tK d e) (tH e) tTensor ∧ DensityCertificate (tTensor (d:=d)) (d+1) (fun _=>1) ∧
      Wgeom (d+1) (tK d e)=κ d ∧
      ∀ p : ℝ,1<p→
        (d+2:ℝ)^((d+2:ℝ)+p)*(κ d)^(2*p)*(Wgeom (d+1) (tK d e))^((d+2:ℝ)-p) <
        (rawA μ (d+2:ℝ) (κ d) (d+2:ℝ) p (tH e) (fun _=>1))^((d+2:ℝ)+p) := by
  obtain ⟨μ,hprob,sp,inv⟩:=known.sphericalExistence d
  letI : IsProbabilityMeasure μ:=hprob
  have model:=translated_model (d:=d) he'
  have den:=translated_model_density d (d+1) le_rfl
  have hW:=Wgeom_ident known.areaFormula inv model le_rfl den
  have hW' : Wgeom (d+1) (tK d e)=κ d := by rw [hW,rawW,Wfun_one,tH_mean sp,mul_one]
  refine ⟨μ,hprob,sp,inv,model,den,hW',?_⟩
  intro p hp
  rw [hW]
  exact unnormalize_A (tH_pos he') ⟨measurable_const,1,1,by norm_num,fun _=>by simp⟩
    (by positivity) (κ_pos d) (tK_affine_failure sp he he' hp)

-- At the final index, the curvature measure is the ball area measure even
-- for nonsmooth K: the mixed-volume definition has no copies of K.
theorem last_W (known : KnownInputs) {d : ℕ} {μ : Measure (sphere d)}
    [IsProbabilityMeasure μ] (inv : RotationalInvariant μ) {S : Set (V d)} {H : sphere d→ℝ}
    (hS : ConvexBody S) (h : IsSupportOf S H) :
    Wgeom 0 S=κ d*E μ H := by
  have model:=harmonic_model (d:=d) (e:=0) (by norm_num)
  have den : DensityCertificate (tensorBil (d:=d) 0) 0 (fun _=>1) := by
    have hh:=harmonic_density known.sylvester d 0 (by omega) 0
    rw [F_zero] at hh
    exact hh
  have he:=known.areaFormula d μ inferInstance inv (K d 0) (supp 0) (tensorBil 0) model 0 (by omega)
    (fun _=>1) den S H hS h
  have hh : Wgeom 0 S=mixedAreaMV 0 (K d 0) S := by unfold Wgeom mixedAreaMV; congr 1
  rw [hh,he]
  congr 1; unfold E; congr 1; funext u; simp

-- Global endpoint equality criterion on genuine support functions.
theorem last_index_global (known : KnownInputs) {d : ℕ} {μ : Measure (sphere d)}
    [IsProbabilityMeasure μ] (sp : SphericalProbability d μ) (inv : RotationalInvariant μ)
    {S : Set (V d)} {H : sphere d→ℝ} (hS : ConvexBody S) (hs : IsSupportOf S H) :
    (1≤Wfun μ H (fun _=>1)*dualfun μ 1 H ∧
      ((Wfun μ H (fun _=>1)*dualfun μ 1 H=1) ↔ ∃c : ℝ,∀u,H u=c)) ∧
    rawA μ (d+2:ℝ) (κ d) 1 1 H (fun _=>1)=(d+2:ℝ)*κ d ∧
    rawG μ (d+2:ℝ) (κ d) 1 1 H (fun _=>1)=(d+2:ℝ)*κ d ∧
    (∀ p>1, (Wfun μ H (fun _=>1))^(1-p)≤(Ofun μ 1 p H (fun _=>1))^(1+p) ∧
       ((Wfun μ H (fun _=>1))^(1-p)=(Ofun μ 1 p H (fun _=>1))^(1+p) ↔ ∃c : ℝ,∀u,H u=c)) := by
  have had : AdmissibleSupport H := ⟨S,hS,hs⟩
  obtain ⟨hH,hc⟩:=known.supportRegularity d H had
  have he : (H=ᵐ[μ] fun _=>E μ H) ↔ ∃c : ℝ,∀u,H u=c := by
    constructor
    · intro hae; exact ⟨_,ae_constant_of_continuous sp hc hae⟩
    · rintro ⟨c,hh⟩
      have hh' : H=fun _=>c := funext hh
      rw [hh',E_const]
  have h1:=endpoint_dual (μ:=μ) hH
  refine ⟨⟨h1.1,h1.2.trans he⟩,?_,?_,?_⟩
  · unfold rawA; rw [Ofun_one_one μ,mul_one]
  · unfold rawG; rw [endpoint_geominimal known.supportRegularity H,mul_one]
  · intro p hp
    have ha:=endpoint_affine (μ:=μ) hH hp
    exact ⟨ha.1,ha.2.trans he⟩

-- The determinant certificate is non-vacuous in every tangent plane.
theorem density_has_frame (known : KnownInputs) {d : ℕ} {Q : sphere d→V d→V d→ℝ}
    {k : ℕ} {D : sphere d→ℝ} (cert : DensityCertificate Q k D) :
    ∀ u : sphere d, ∃ t : TangentFrame u,
      (modelDet Q u t).coeff k/((d+1).choose k:ℝ)=D u := by
  intro u
  obtain ⟨t⟩:=known.frames d u
  exact ⟨t,cert u t⟩

theorem K_volume_positive {d : ℕ} {e : ℝ} (he : |e|<1/3) : 0<(volume (K d e)).toReal := by
  have hp : 0<volume (K d e) := Measure.measure_pos_of_nonempty_interior _ ⟨0,K_originInterior he⟩
  have hf : volume (K d e)<⊤ := (K_compact he).measure_lt_top
  exact ENNReal.toReal_pos hp.ne' hf.ne

-- Constant support at the last index is equivalent to an origin-centered
-- ball; the following is the original (unnormalized) Santaló endpoint.
theorem last_S_literal (known : KnownInputs) {d : ℕ} {μ : Measure (sphere d)}
    [IsProbabilityMeasure μ] (sp : SphericalProbability d μ) (inv : RotationalInvariant μ)
    {S : Set (V d)} {H : sphere d→ℝ} (hS : ConvexBody S) (hs : IsSupportOf S H) :
    (κ d)^2≤Wgeom 0 S*WdualGeom μ 1 S ∧
    ((κ d)^2=Wgeom 0 S*WdualGeom μ 1 S ↔ ∃c : ℝ,∀u,H u=c) := by
  have hg:=last_index_global known sp inv hS hs
  have hH:=(known.supportRegularity d H ⟨S,hS,hs⟩).1
  rw [last_W known inv hS hs,Wdual_ident μ hs hH]
  unfold rawDual
  rw [←Wfun_one μ H]
  have he : (κ d*Wfun μ H (fun _=>1))*(κ d*dualfun μ 1 H)=(κ d)^2*(Wfun μ H (fun _=>1)*dualfun μ 1 H) := by ring
  rw [he]
  have hp:=sq_pos_of_pos (κ_pos d)
  constructor
  · have hh:=mul_le_mul_of_nonneg_left hg.1.1 hp.le
    rwa [mul_one] at hh
  · constructor
    · intro hh
      apply hg.1.2.1
      have hh' : (κ d)^2*1=(κ d)^2*(Wfun μ H (fun _=>1)*dualfun μ 1 H) := by simpa using hh
      exact (mul_left_cancel₀ hp.ne' hh').symm
    · intro hh
      rw [hg.1.2.2 hh,mul_one]


#print axioms MF.polarRadius_eq
#print axioms MF.Wdual_ident
#print axioms MF.literal_failures
#print axioms MF.ma_feng_positive_indices
#print axioms MF.literal_i0_uncentered
#print axioms MF.last_W
#print axioms MF.last_index_global

#print axioms MF.density_has_frame
#print axioms MF.K_volume_positive
#print axioms MF.last_S_literal
