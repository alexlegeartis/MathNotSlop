module

public import TwistMetric
public import DifferentialGeometry.Topology.FundamentalGroup.Sphere
public import DifferentialGeometry.Topology.Covering.SmoothLift.Regularity
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Topology.Homotopy.Lifting

@[expose] public section

noncomputable section
open Real Set Module Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff RealInnerProductSpace ContinuousMap
namespace Katz.Twist
variable {m d : ℕ} (G : Model m d)

def north : S m d :=
  ⟨WithLp.toLp 2 (0, EuclideanSpace.single G.axis 1), by
    rw [Metric.mem_sphere, dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp⟩

theorem turn_north (k : ℤ) : turn G k (north G) = north G := by
  apply Subtype.ext
  apply ambient_ext <;> intro i <;> simp [turn,rot,north]

theorem warp_north : warp G (north G) = 1 := by
  simp [warp,weight,north,angular]; rfl

variable [NeZero m] [NeZero d]

include G in
theorem sphere_simple : SimplyConnectedSpace (S m d) := by
  have hn : ‖(north G).val‖ = 1 := by simp
  have hw := (norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero : ‖(north G).val‖ ≠ 0))
  apply Topology.simplyConnectedSpace_sphere_of_orthogonal_rank_gt_one _ hn
  rw [← Module.finrank_eq_rank', Submodule.finrank_orthogonal_span_singleton (n := dim m d) hw]
  exact_mod_cast (show 1 < dim m d by unfold dim; have := NeZero.ne m; have := NeZero.ne d; omega)

include G in
theorem cover_simple : SimplyConnectedSpace (Cover m d) := by
  let _ := sphere_simple G
  let e : Cover m d ≃ₕ S m d :=
    ((ContinuousMap.HomotopyEquiv.refl (S m d)).prodCongr
      (ContractibleSpace.hequiv_unit ℝ).some).trans
        (Homeomorph.prodUnique (S m d) Unit).toHomotopyEquiv
  exact e.simplyConnectedSpace

omit [NeZero d] in
theorem proj_local_one : IsLocalDiffeomorph (model m d) (model m d) 1 (proj G) := by
  intro x
  obtain ⟨e,he,h⟩ := proj_local G x
  exact ⟨⟨e.toPartialEquiv,e.open_source,e.open_target,e.contMDiffOn_toFun.of_le (by simp),
    e.contMDiffOn_invFun.of_le (by simp)⟩,he,h⟩

/-- All C¹ loops, with no endpoint velocity condition. -/
structure Loop where
  path : ℝ → Space G
  smooth : ContMDiff 𝓘(ℝ) (model m d) 1 path
  closes : path 1 = path 0

def Loop.rep (c : Loop G) : Path (c.path 0) (c.path 0) :=
  ⟨⟨fun s ↦ c.path s, c.smooth.continuous.comp continuous_subtype_val⟩,rfl,c.closes⟩

def Loop.cls (c : Loop G) : FundamentalGroup (Space G) (c.path 0) :=
  FundamentalGroup.fromPath (.mk (c.rep G))

abbrev Essential := {c : Loop G // c.cls G ≠ 1}

structure Up where
  path : ℝ → Cover m d
  smooth : ContMDiff 𝓘(ℝ) (model m d) 1 path
  k : ℤ
  nz : k ≠ 0
  closes : path 1 = shift G k • path 0

def deckIso (x : Cover m d) : FundamentalGroup (Space G) (proj G x) ≃* (Deck G)ᵐᵒᵖ :=
  let _ := cover_simple G
  (proj_cover G).fundamentalGroupEquiv ⟨x, rfl⟩

variable {G}

omit [NeZero d] in
def below (p : ℝ → Cover m d) (hs : ContMDiff 𝓘(ℝ) (model m d) 1 p)
    (k : Deck G) (hk : p 1 = k • p 0) : Loop G :=
  ⟨proj G ∘ p, (proj_local_one G).contMDiff.comp hs,
    (proj_eq G _ _).mpr ⟨k,hk.symm⟩⟩

theorem deckIso_below (p : ℝ → Cover m d) (hs : ContMDiff 𝓘(ℝ) (model m d) 1 p)
    (k : Deck G) (hk : p 1 = k • p 0) :
    deckIso G (p 0) ((below p hs k hk).cls G) = MulOpposite.op k :=
  (proj_cover G).fundamentalGroupToMulOpposite_apply_mk_eq
    (e := ⟨p 0,rfl⟩) (γ := (below p hs k hk).rep G)
    (Γ := ⟨fun t ↦ p t,hs.continuous.comp continuous_subtype_val⟩) rfl rfl hk

def Up.project (c : Up G) : Essential G :=
  ⟨below c.path c.smooth (shift G c.k) c.closes, by
    intro h
    have H := deckIso_below c.path c.smooth (shift G c.k) c.closes
    erw [h, map_one (deckIso G (c.path 0))] at H
    exact c.nz (congrArg (fun k : (Deck G)ᵐᵒᵖ ↦ power G k.unop) H.symm)⟩

theorem all_lift (c : Essential G) : ∃ p : Up G, (p.project.val.path) = c.val.path := by
  obtain ⟨⟨f,hs,he⟩,hn⟩ := c
  obtain ⟨x,hx⟩ := Quotient.mk_surjective (f 0)
  obtain ⟨p,_,hp,hs'⟩ := Topology.exists_contMDiff_lift_of_simplyConnected
    (proj_cover G).isCoveringMap (proj_local_one G) f hs 0 x hx
  obtain ⟨k,hk⟩ := (proj_eq G (p 1) (p 0)).mp (by rw [hp,hp,he])
  have nz : power G k ≠ 0 := by
    intro hz
    have hk1 : k = 1 := congrArg (shift G) hz
    have hcls : (below p hs' k hk.symm).cls G = 1 := by
      apply (deckIso G (p 0)).injective
      erw [deckIso_below, map_one (deckIso G (p 0))]
      rw [hk1]
      rfl
    have hloop : below p hs' k hk.symm = (⟨f,hs,he⟩ : Loop G) := by
      have hf : proj G ∘ p = f := funext hp
      cases hf
      rfl
    rw [hloop] at hcls
    exact hn hcls
  exact ⟨⟨p,hs',power G k,nz,hk.symm⟩, funext hp⟩

def meridian (G : Model m d) : Up G where
  path s := (north G, s)
  smooth := contMDiff_const.prodMk contMDiff_id
  k := 1
  nz := one_ne_zero
  closes := Prod.ext (turn_north G 1).symm (by
    change (1 : ℝ) = 0 + ((1 : ℤ) : ℝ); simp)

instance (G : Model m d) : Nonempty (Essential G) := ⟨(meridian G).project⟩
end Katz.Twist
