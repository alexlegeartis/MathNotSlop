import Acts
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Group.WithOne.Defs
import Mathlib.Algebra.Group.Opposite

namespace Miller
universe u v
variable {M : Type u} [Monoid M] {A : Type v} [RAct M A]

/-- Every finite act over a finite monoid has a finite presentation,
including the empty act. Use all the elements as generators and the
finite kernel relation itself. -/
theorem finite_act_fp [Finite M] [Finite A] : FP M A := by
  classical
  let := Fintype.ofFinite M
  let := Fintype.ofFinite A
  let e := Fintype.equivFin A
  let f : Fin (Fintype.card A)×M→A := fun x=>e.symm x.1⋆x.2
  let X : Set ((Fin (Fintype.card A)×M)×(Fin (Fintype.card A)×M)) :=
    {p | f p.1=f p.2}
  have hX : X.Finite := Set.toFinite _
  have hom : Hom (M:=M) f := by
    rintro ⟨i,m⟩ t
    change e.symm i⋆(m*t)=(e.symm i⋆m)⋆t
    exact (act_mul _ _ _).symm
  have surj : Function.Surjective f := by
    intro a; exact ⟨(e a,1),by simp [f]⟩
  refine ⟨_,X,f,hX,hom,surj,?_⟩
  intro x y
  exact ⟨fun h=>gen_rel (show (x,y)∈X from h),fun h=>gen_sound h f hom (fun _ _ hp=>hp)⟩

theorem finite_monoid_coherent [Finite M] : RightCoherent.{u,v} M := by
  intro A hA hFP U hU hUg
  obtain ⟨k,X,f,h⟩ := hFP
  classical
  let := Fintype.ofFinite M
  let : Finite A := Finite.of_surjective f h.2.2.1
  let : RAct M U := subAct U hU
  have : Finite U := Finite.of_injective (fun x : U=>x.val) Subtype.val_injective
  exact finite_act_fp

end Miller
