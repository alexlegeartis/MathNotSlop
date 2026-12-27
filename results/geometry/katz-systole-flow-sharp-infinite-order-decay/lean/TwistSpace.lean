module

public import Winding
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-! The smooth free action defining the twisted cylinder. The sphere here has
unit radius and its round metric will be multiplied by R². -/

noncomputable section
open Real Set Metric Module
open scoped Manifold ContDiff
namespace Katz.Twist
variable {m d : ℕ}

abbrev Ambient (m d : ℕ) :=
  WithLp 2 (EuclideanSpace ℂ (Fin m) × EuclideanSpace ℝ (Fin d))

abbrev S (m d : ℕ) := sphere (0 : Ambient m d) 1
abbrev Cover (m d : ℕ) := S m d × ℝ
abbrev dim (m d : ℕ) := 2*m+d-1
abbrev model (m d : ℕ) := (𝓡 (dim m d)).prod 𝓘(ℝ, ℝ)

theorem ambient_dim : finrank ℝ (Ambient m d) = 2*m+d := by
  rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℂ (Fin m) × EuclideanSpace ℝ (Fin d))).finrank_eq,
    finrank_prod, ← finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex,
    finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]

instance rank [NeZero m] : Fact (finrank ℝ (Ambient m d) = dim m d + 1) :=
  ⟨by rw [ambient_dim]; unfold dim; have := NeZero.ne m; omega⟩

lemma norm_sq (p : Ambient m d) :
    ‖p‖^2 = (∑ i, ‖p.fst i‖^2) + (∑ i, (p.snd i)^2) := by
  simp [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

@[ext] lemma ambient_ext {p q : Ambient m d} (hz : ∀ i, p.fst i = q.fst i)
    (hw : ∀ j, p.snd j = q.snd j) : p = q := by
  apply (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℂ (Fin m) × EuclideanSpace ℝ (Fin d))).injective
  exact Prod.ext (PiLp.ext hz) (PiLp.ext hw)

variable (G : Model m d)

def rot (G : Model m d) (k : ℤ) : Ambient m d →ₗᵢ[ℝ] Ambient m d where
  toFun p := WithLp.toLp 2 (WithLp.toLp 2 (fun j ↦ phase (k * G.θ j) 1 * p.fst j), p.snd)
  map_add' x y := by
    apply ambient_ext <;> intro j <;> simp [mul_add]
  map_smul' a p := by
    apply ambient_ext <;> intro j <;> simp [Complex.real_smul, mul_left_comm]
  norm_map' p := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [norm_sq]

lemma rot_add (k l : ℤ) (p : Ambient m d) : rot G (k+l) p = rot G k (rot G l p) := by
  apply ambient_ext <;> intro j <;> simp [rot, add_mul, ← mul_assoc, phase_add]

lemma rot_zero (p : Ambient m d) : rot G 0 p = p := by
  apply ambient_ext <;> intro j <;> simp [rot, phase]

def turn (k : ℤ) (x : S m d) : S m d :=
  ⟨rot G k x.val, by simp⟩

def Deck (_G : Model m d) := Multiplicative ℤ

instance : CommGroup (Deck G) := inferInstanceAs (CommGroup (Multiplicative ℤ))

abbrev shift (k : ℤ) : Deck G := Multiplicative.ofAdd k
abbrev power (k : Deck G) : ℤ := Multiplicative.toAdd k

instance : MulAction (Deck G) (Cover m d) where
  smul k x := (turn G (power G k) x.1, x.2 + power G k)
  one_smul x := Prod.ext (Subtype.ext (rot_zero G x.1)) (by
    change x.2 + ((0 : ℤ) : ℝ) = x.2; simp)
  mul_smul k l x := Prod.ext (Subtype.ext (rot_add G (power G k) (power G l) x.1)) (by
    change x.2 + ((power G k + power G l : ℤ) : ℝ) =
      x.2 + (power G l : ℝ) + (power G k : ℝ)
    push_cast; ring)

lemma height (k : Deck G) (x : Cover m d) : (k • x).2 = x.2 + power G k := rfl

instance : IsCancelSMul (Deck G) (Cover m d) := by
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  intro k x h
  have t := congrArg Prod.snd h
  rw [height] at t
  have h0 := Int.cast_eq_zero.mp (show (power G k : ℝ) = 0 by linarith)
  exact congrArg (shift G) h0

instance : ProperlyDiscontinuousSMul (Deck G) (Cover m d) where
  finite_disjoint_inter_image {K L} hK hL := by
    obtain ⟨a, ha⟩ := hK.bddBelow_image continuous_snd.continuousOn
    obtain ⟨b, hb⟩ := hK.bddAbove_image continuous_snd.continuousOn
    obtain ⟨u, hu⟩ := hL.bddBelow_image continuous_snd.continuousOn
    obtain ⟨v, hv⟩ := hL.bddAbove_image continuous_snd.continuousOn
    refine ((finite_Icc ⌈u-b⌉ ⌊v-a⌋).image (shift G)).subset ?_
    rintro k ⟨_, ⟨x,hx,rfl⟩, h⟩
    refine ⟨power G k, ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩, rfl⟩
    · have h' := hu (mem_image_of_mem Prod.snd h)
      rw [height] at h'
      linarith [hb (mem_image_of_mem Prod.snd hx)]
    · have h' := hv (mem_image_of_mem Prod.snd h)
      rw [height] at h'
      linarith [ha (mem_image_of_mem Prod.snd hx)]

variable [NeZero m]

theorem turn_smooth (k : ℤ) : ContMDiff (𝓡 (dim m d)) (𝓡 (dim m d)) ∞ (turn G k) :=
  ((rot G k).toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere
    (fun p ↦ (turn G k p).property)

instance : ContMDiffConstSMul (model m d) ∞ (Deck G) (Cover m d) :=
  ⟨fun k ↦ (turn_smooth G (power G k)).prodMap
    (show ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ ↦ t + (power G k : ℝ)) from
      (contDiff_id.add contDiff_const).contMDiff)⟩

instance : ContinuousConstSMul (Deck G) (Cover m d) :=
  ⟨fun k ↦ (turn_smooth G (power G k)).continuous.prodMap
    (continuous_id.add (continuous_const (y := (power G k : ℝ))))⟩

abbrev Space := MulAction.orbitRel.Quotient (Deck G) (Cover m d)
def proj : Cover m d → Space G := Quotient.mk''

omit [NeZero m] in
lemma proj_eq (x y : Cover m d) : proj G x = proj G y ↔ ∃ k : Deck G, k • y = x :=
  ⟨fun h ↦ MulAction.orbitRel_apply.mp (Quotient.exact h),
    fun h ↦ Quotient.sound (MulAction.orbitRel_apply.mpr h)⟩

theorem proj_cover : IsQuotientCoveringMap (proj G) (Deck G) :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

instance : CompactSpace (Space G) := by
  have h : IsCompact ((proj G) '' (univ ×ˢ Icc (0 : ℝ) 1)) :=
    (isCompact_univ.prod isCompact_Icc).image (proj_cover G).isCoveringMap.continuous
  rw [← isCompact_univ_iff]
  apply h.of_isClosed_subset isClosed_univ
  intro z _
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
  let k := shift G (-⌊x.2⌋)
  refine ⟨k • x, ⟨mem_univ _, ?_⟩, (proj_eq G _ _).mpr ⟨k,rfl⟩⟩
  rw [height]
  change x.2 + ((-⌊x.2⌋ : ℤ) : ℝ) ∈ Icc (0 : ℝ) 1
  push_cast
  constructor <;> linarith [Int.floor_le x.2, Int.lt_floor_add_one x.2]

end Katz.Twist
