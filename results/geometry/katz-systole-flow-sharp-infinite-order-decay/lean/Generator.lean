module

public import Winding
public import Minima
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

/-! The projected class of a minimizing loop generates the circle fundamental
group. The infinite order assertion in Winding concerns the product itself. -/
noncomputable section
open Set
namespace Katz.Lift
variable {m d : ℕ} {G : Model m d} (c : Lift G)

private abbrev cover := AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)
private def point : ((↑) : ℝ → Circle1) ⁻¹' {(c.τ 0 : Circle1)} := ⟨c.τ 0, rfl⟩

private def shift (a : FundamentalGroup Circle1 ↑(c.τ 0)) : AddSubgroup.zmultiples (1 : ℝ) :=
  (cover.fundamentalGroupToMulOpposite c.point a).unop.toAdd

private lemma shift_inj : Function.Injective c.shift := by
  intro a b h
  exact cover.fundamentalGroupToMulOpposite_injective c.point (MulOpposite.unop_injective h)

private lemma shift_class : (c.shift c.circleClass : ℝ) = c.k := by
  have h := cover.unop_fundamentalGroupToMulOpposite_smul (e := c.point) (γ := c.circleClass)
  change (c.shift c.circleClass : ℝ) + c.τ 0 =
    ((AddCircle.isCoveringMap_coe (1 : ℝ)).monodromy c.circleClass.asHom c.point).val at h
  have t := c.translate c.point
  change _ = c.τ 0 + (c.k : ℝ) at t
  exact add_right_cancel ((h.trans t).trans (add_comm _ _))

private lemma shift_pow (n : ℤ) :
    (c.shift (c.circleClass ^ n) : ℝ) = n * (c.k : ℝ) := by
  have h : c.shift (c.circleClass ^ n) = n • c.shift c.circleClass := by
    unfold shift
    rw [map_zpow, MulOpposite.unop_zpow]
    rfl
  rw [h, AddSubgroup.coe_zsmul, zsmul_eq_mul, shift_class]

theorem generator_of_unit (hk : c.k = 1 ∨ c.k = -1) (a : FundamentalGroup Circle1 ↑(c.τ 0)) :
    ∃ n : ℤ, c.circleClass ^ n = a := by
  obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (c.shift a).property
  rw [zsmul_eq_mul, mul_one] at hn
  refine ⟨n * c.k, c.shift_inj (Subtype.ext ?_)⟩
  rw [shift_pow, Int.cast_mul, ← hn, mul_assoc, ← sq]
  rcases hk with hk|hk <;> simp [hk]

theorem circle_generator (hc : c.E = 1) (a : FundamentalGroup Circle1 ↑(c.τ 0)) :
    ∃ n : ℤ, c.circleClass ^ n = a :=
  c.generator_of_unit (c.vertical_of_min hc).1 a

end Katz.Lift
