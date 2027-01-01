import ModelBridge
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
open MeasureTheory Set MeasurableSpace
namespace Lauritzen
lemma prefix_unique (P Q : Law) (hp : P univ=1) (hq : Q univ=1)
    (h : ∀ x:List ℕ, P.real (cyl x)=Q.real (cyl x)) : P=Q := by
  letI : IsProbabilityMeasure P := ⟨hp⟩
  letI : IsProbabilityMeasure Q := ⟨hq⟩
  let C := Set.range cyl
  have nest (x y : List ℕ) (w : Omega) (hx : w ∈ cyl x) (hy : w ∈ cyl y)
      (hl : x.length ≤ y.length) : cyl y ⊆ cyl x := by
    intro v hv i
    let j : Fin y.length := ⟨i.val, i.isLt.trans_le hl⟩
    exact (hv j).trans ((hy j).symm.trans (hx i))
  have piC : IsPiSystem C := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ ⟨w,hx,hy⟩
    rcases le_total x.length y.length with hl|hl
    · exact ⟨y,(inter_eq_right.mpr (nest x y w hx hy hl)).symm⟩
    · exact ⟨x,(inter_eq_left.mpr (nest y x w hy hx hl)).symm⟩
  refine MeasureTheory.ext_of_generate_finite C ?_ piC ?_ (hp.trans hq.symm)
  · apply le_antisymm
    · unfold Omega
      rw [MeasurableSpace.pi]
      refine iSup_le fun i => ?_
      rintro _ ⟨S,_,rfl⟩
      let T := {a : Fin (i+1) → ℕ // a (Fin.last i) ∈ S}
      have hc (a: Fin (i+1) → ℕ) (ω:Omega) :
          ω ∈ cyl (List.ofFn a) ↔ ∀ j:Fin (i+1), ω j.val=a j := by
            rw [cyl_iff_pref,List.length_ofFn]
            constructor
            · intro H j
              have he : (fun j:Fin (i+1)=>ω j.val)=a := List.ofFn_injective H
              exact congrFun he j
            · intro H
              unfold pref
              congr 1; funext j; exact H j
      have he : (fun ω:Omega=>ω i) ⁻¹' S = ⋃ a:T,cyl (List.ofFn a.val) := by
        ext ω
        rw [mem_iUnion]
        constructor
        · intro hw
          exact ⟨⟨fun j=>ω j.val,hw⟩,(hc _ _).mpr (fun _=>rfl)⟩
        · rintro ⟨a,ha⟩
          change ω i ∈ S
          exact ((hc _ _).mp ha (Fin.last i)).symm ▸ a.property
      rw [he]
      apply MeasurableSet.iUnion
      intro a
      exact
        measurableSet_generateFrom (show cyl (List.ofFn a.val) ∈ C from ⟨_,rfl⟩)
    · apply generateFrom_le
      rintro _ ⟨x,rfl⟩
      exact cyl_measurable x
  · rintro _ ⟨x,rfl⟩
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (measure_ne_top Q _)).mp (h x)
end Lauritzen
