module

public import LiftCoordinates
public import Shortest
public import Frame
public import WarpDerivative

@[expose] public section

noncomputable section
open Real Set Module Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff RealInnerProductSpace
namespace Katz.Twist
variable {m d : ℕ} (G : Model m d)

variable [NeZero m] {G}
namespace Up

theorem coords_length (p : Up G) : p.length (initial G) =
    Katz.length (stateMetric G) p.coords := by
  refine intervalIntegral.integral_congr fun s _ ↦ congrArg Real.sqrt ?_
  rw [sq,upMetric,initial_pull,norm_coords]; rfl

theorem rigidity (p : Up G) (hp : p.length (initial G) = 1) :
    (p.k = 1 ∨ p.k = -1) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      (p.path s).1 = (p.path 0).1 ∧ (p.vel s).1 = 0 ∧ weight G (p.path s).1 = 0 := by
  rw [coords_length] at hp
  have he := p.coords.straight_min hp
  have hv := p.coords.linearHeight.vertical_of_min he
  refine ⟨hv.1,fun s hs ↦ ?_⟩
  have hx := p.coords.linearHeight.coordinates he hs
  have hpos : p.pos s = p.pos 0 := ambient_ext hx.1 hx.2.1
  have hw : p.speed s = 0 := ambient_ext (hv.2 s hs).1 (hv.2 s hs).2.1
  have hz : (p.path s).1 = (p.path 0).1 := Subtype.ext (smul_right_injective _ G.pos.ne' hpos)
  refine ⟨hz,?_,?_⟩
  · have hd : dIncl (n := dim m d) (p.path s).1 (p.vel s).1 = 0 :=
      (smul_eq_zero.mp hw).resolve_left G.pos.ne'
    exact by_contra fun h ↦ dIncl_ne_zero (n := dim m d) h hd
  · rw [← p.weight_coords]
    exact p.coords.linearHeight.weight_zero he hs

theorem axis (p : Up G) (hp : p.length (initial G) = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    A G (p.path s).1 = 0 :=
  norm_eq_zero.mp (sq_eq_zero_iff.mp (((p.rigidity hp).2 s hs).2.2))

theorem critical (p : Up G) (hp : p.length (initial G) = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (v : V (p.path s).1) : mvfderiv (𝓡 (dim m d)) (warp G) (p.path s).1 v = 0 := by
  rw [warp_deriv,b,p.axis hp hs,inner_zero_left,mul_zero]

end Up

variable [NeZero d]

theorem Up.deck_class (p : Up G) :
    deckIso G (p.path 0) (p.project.val.cls G) = MulOpposite.op (shift G p.k) :=
  deckIso_below p.path p.smooth _ p.closes

theorem Up.generates (p : Up G) (hp : p.length (initial G) = 1)
    (a : FundamentalGroup (Space G) (proj G (p.path 0))) : ∃ n : ℤ, (p.project.val.cls G)^n = a := by
  let e := deckIso G (p.path 0)
  let k := power G (e a).unop
  refine ⟨k * p.k, e.injective ?_⟩
  erw [map_zpow,show e (p.project.val.cls G) = _ from p.deck_class,← MulOpposite.op_zpow]
  have he : (shift G p.k) ^ (k * p.k) = shift G k := by
    change (Multiplicative.ofAdd p.k) ^ (k*p.k) = Multiplicative.ofAdd k
    rw [← ofAdd_zsmul,zsmul_eq_mul]
    rcases (p.rigidity hp).1 with h|h <;> simp [h]
  rw [he]
  rfl

theorem Up.infinite (p : Up G) : ¬ IsOfFinOrder (p.project.val.cls G) := by
  rintro h
  obtain ⟨n,hn,he⟩ := h.exists_pow_eq_one
  have hh := congrArg (deckIso G (p.path 0)) he
  erw [map_pow,p.deck_class,map_one (deckIso G (p.path 0)),← MulOpposite.op_pow] at hh
  have h' : (Multiplicative.ofAdd p.k)^n = Multiplicative.ofAdd 0 :=
    congrArg MulOpposite.unop hh
  rw [← ofAdd_nsmul,nsmul_eq_mul] at h'
  exact (mul_ne_zero (Int.natCast_ne_zero.mpr hn.ne') p.nz)
    (Multiplicative.ofAdd.injective h')

end Katz.Twist
