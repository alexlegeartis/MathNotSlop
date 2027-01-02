import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace Interp
noncomputable section
abbrev F := ZMod 2
abbrev Form (V : Type*) [AddCommGroup V] [Module F V] := V →ₗ[F] (V →ₗ[F] F)
variable {V : Type*} [AddCommGroup V] [Module F V]
def wedge (u v : V →ₗ[F] F) : Form V := u.smulRight v + v.smulRight u
@[simp] lemma wedge_apply (u v : V →ₗ[F] F) (x y : V) :
    wedge u v x y = u x * v y + v x * u y := by simp [wedge]
lemma wedge_comm (u v : V →ₗ[F] F) : wedge u v = wedge v u := add_comm _ _
lemma wedge_add (u v w : V →ₗ[F] F) : wedge u (v+w) = wedge u v + wedge u w := by
  ext x y; simp;ring
lemma wedge_alt (u v : V →ₗ[F] F) (x : V) : wedge u v x x=0 := by
  rw [wedge_apply,mul_comm (u x),CharTwo.add_self_eq_zero]
def rnk (B : Form V) := Module.finrank F (LinearMap.range B)
variable [FiniteDimensional F V]
lemma rank_oneway {B B' : Form V} {u v : V →ₗ[F] F} (h : B'=B+wedge u v) :
    rnk B' ≤ rnk B+2 := by
  let f : Bool → (V →ₗ[F] F) := fun b => if b then u else v
  let P := Submodule.span F (Set.range f)
  have hu : u ∈ P := Submodule.subset_span ⟨true,rfl⟩
  have hv : v ∈ P := Submodule.subset_span ⟨false,rfl⟩
  have hp : Module.finrank F P ≤ 2 := by
    change (Set.range f).finrank F ≤ 2
    exact (finrank_range_le_card (R:=F) f).trans (by decide)
  have sub : LinearMap.range B' ≤ LinearMap.range B ⊔ P := by
    rintro _ ⟨x,rfl⟩
    rw [h]
    exact Submodule.mem_sup.mpr ⟨B x,⟨x,rfl⟩,wedge u v x,
      P.add_mem (P.smul_mem (u x) hv) (P.smul_mem (v x) hu),rfl⟩
  exact (Submodule.finrank_mono sub).trans
    ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left hp _))
theorem rank_step {B B' : Form V} {u v : V →ₗ[F] F} (h : B'=B+wedge u v) :
    rnk B' ≤ rnk B+2 ∧ rnk B ≤ rnk B'+2 := by
  refine ⟨rank_oneway h,rank_oneway (u:=u) (v:=v) ?_⟩
  rw [h,add_assoc]
  have e : wedge u v + wedge u v = 0 := by
    ext x y
    change wedge u v x y + wedge u v x y = 0
    exact CharTwo.add_self_eq_zero _
  rw [e,add_zero]
lemma active_left {B B' : Form V} {u v : V →ₗ[F] F} {c : V}
    (h : B'=B+wedge u v) (ha : ∀ x, B x x=0) (hc : B c=0) (hu : u c ≠ 0) :
    rnk B ≤ rnk B' := by
  let P : V →ₗ[F] V := LinearMap.id - u.smulRight ((u c)⁻¹ • c)
  have pe (x) : P x = x - (u x * (u c)⁻¹) • c := by simp [P,smul_smul]
  have pu (x) : u (P x)=0 := by
    rw [pe,map_sub,map_smul,smul_eq_mul,mul_assoc,inv_mul_cancel₀ hu,mul_one,sub_self]
  have bc (x) : B x c=0 := by
    have hh := ha (x+c)
    simpa [map_add,hc,ha x] using hh
  let T : (V →ₗ[F] F) →ₗ[F] (V →ₗ[F] F) :=
    { toFun := fun l => l.comp P
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have sub : LinearMap.range B ≤ (LinearMap.range B').map T := by
    rintro _ ⟨x,rfl⟩
    refine ⟨B' (P x),⟨P x,rfl⟩,?_⟩
    ext y
    change B' (P x) (P y) = B x y
    rw [h,LinearMap.add_apply,LinearMap.add_apply,wedge_apply,pu,pu,zero_mul,mul_zero,
      add_zero,add_zero,pe,pe]
    simp only [map_sub,map_smul,hc,smul_zero,sub_zero,bc]
  exact (Submodule.finrank_mono sub).trans (Submodule.finrank_map_le T _)
theorem activation {B B' : Form V} {u v : V →ₗ[F] F} {c : V}
    (h : B'=B+wedge u v) (ha : ∀ x, B x x=0) (hc : B c=0) (hn : B' c ≠ 0) :
    rnk B ≤ rnk B' := by
  by_cases hu : u c = 0
  · have hv : v c ≠ 0 := by
      intro hv
      apply hn
      ext y
      simp [h,hc,hu,hv]
    rw [wedge_comm] at h
    exact active_left h ha hc hv
  exact active_left h ha hc hu
end
end Interp
