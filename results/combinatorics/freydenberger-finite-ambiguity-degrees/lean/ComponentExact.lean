import ComponentBound
import Upper
namespace FA

/-- The two original generic witnesses in Mateescu–Salomaa Lemma 9. -/
def genericShort (u v w : Word) (M : MSHyp u v w) : Pair :=
  (⟨w++u,by simp [M.un]⟩,⟨u++v++w++v++w,by simp [M.wn]⟩)
def genericLong (u v w : Word) (M : MSHyp u v w) : Pair :=
  (⟨w++u++u++v++w,by simp [M.wn]⟩,⟨v++w,by simp [M.wn]⟩)

theorem generic_witness_equal (u v w : Word) (M : MSHyp u v w) :
    component u v w (genericShort u v w M)=component u v w (genericLong u v w M) := by
  simp only [component,componentWord,genericShort,genericLong,x,y,List.append_assoc]

theorem generic_witness_ne (u v w : Word) (M : MSHyp u v w) :
    genericShort u v w M≠genericLong u v w M := by
  intro E
  have H := congrArg (fun p : Pair=>(x p).length) E
  simp only [genericShort,genericLong,x,List.length_append] at H
  have hk := List.length_pos_iff.2 M.un
  omega

/-- The historical lemma, with both its upper bound and attainment, proved
without any mathematical hypothesis beyond its original word conditions. -/
theorem component_exact_two (u v w : Word) (M : MSHyp u v w) :
    ExactlyDegree (component u v w) 2 := by
  have HB : Bool ≃ Fin 2 := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun t=>?_,component u v w (genericShort u v w M),?_⟩
  · obtain ⟨e⟩ := ms_bound_proved u v w M t
    exact ⟨e.trans HB.toEmbedding⟩
  · let t := component u v w (genericShort u v w M)
    let e : Bool ↪ Fibre (component u v w) t := {
      toFun := fun b=>if b then ⟨genericShort u v w M,rfl⟩ else
        ⟨genericLong u v w M,(generic_witness_equal u v w M).symm⟩
      inj' := by
        intro a b E
        have H := congrArg Subtype.val E
        cases a <;> cases b <;> simp_all [generic_witness_ne u v w M,Ne.symm (generic_witness_ne u v w M)] }
    exact ⟨HB.symm.toEmbedding.trans e⟩
end FA
