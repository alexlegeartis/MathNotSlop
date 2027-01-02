import Mathlib.Topology.ClopenBox
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Perfect
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic
open Set Topology TopologicalSpace
namespace FGP.Collapse
noncomputable section
variable {Y K : Type*} {B : Set Y} (p : B → K)
open scoped Classical
def tag (y : Y) : K ⊕ Y := if h : y∈B then .inl (p ⟨y,h⟩) else .inr y
abbrev Space := Quotient (Setoid.ker (tag p))
def q : Y → Space p := Quotient.mk _
lemma onto : Function.Surjective (q p) := Quotient.mk_surjective
lemma eq {x y : Y} : q p x = q p y ↔ tag p x = tag p y :=
  ⟨Quotient.exact,fun e => @Quotient.sound Y (Setoid.ker (tag p)) x y e⟩
lemma single {x y : Y} (hx : x∉B) (e : q p x = q p y) : x=y := by
  rw [eq] at e
  by_cases hy : y∈B <;> simp [tag,hx,hy] at e
  exact e
lemma inside (x y : B) : q p x = q p y ↔ p x=p y := by
  rw [eq]; simp [tag,x.property,y.property]
variable (hp : Function.Surjective p)
def i (hp : Function.Surjective p) (k : K) := q p (hp k).choose
lemma ib (b : B) : i p hp (p b)=q p b := (inside p _ _).mpr (hp (p b)).choose_spec
lemma inj : Function.Injective (i p hp) := by
  intro x y h
  have e := (inside p (hp x).choose (hp y).choose).mp h
  rwa [(hp x).choose_spec,(hp y).choose_spec] at e
lemma mem (x : Y) : q p x ∈ range (i p hp) ↔ x∈B := by
  refine ⟨?_,fun h => ⟨_,ib p hp ⟨x,h⟩⟩⟩
  rintro ⟨k,hk⟩
  by_contra h
  have e : x=(hp k).choose.val := single p h hk.symm
  exact h (e.symm ▸ (hp k).choose.property)
variable [TopologicalSpace Y] [TopologicalSpace K]
lemma quotient : IsQuotientMap (q p) := isQuotientMap_quotient_mk'
lemma cq : Continuous (q p) := (quotient p).continuous
variable (S : Y ≃ₜ Y) (hB : ∀ y, S y ∈ B ↔ y ∈ B) (f : K → K)
def F (hs : ∀ b : B, p ⟨S b,(hB b).mpr b.property⟩ = f (p b)) : Space p → Space p :=
  Quotient.lift (fun y => q p (S y)) (by
    intro x y h
    have e : q p x = q p y := Quotient.sound h
    by_cases hx : x∈B
    · by_cases hy : y∈B
      · exact (inside p ⟨S x,(hB x).mpr hx⟩ ⟨S y,(hB y).mpr hy⟩).mpr
          ((hs ⟨x,hx⟩).trans ((congrArg f ((inside p ⟨x,hx⟩ ⟨y,hy⟩).mp e)).trans (hs ⟨y,hy⟩).symm))
      · exact congrArg (fun z => q p (S z)) (single p hy e.symm).symm
    · exact congrArg (fun z => q p (S z)) (single p hx e))
variable (hs : ∀ b : B, p ⟨S b,(hB b).mpr b.property⟩ = f (p b))
lemma comm (y : Y) : F p S hB f hs (q p y) = q p (S y) := rfl
lemma cf : Continuous (F p S hB f hs) :=
  (quotient p).continuous_iff.mpr ((cq p).comp S.continuous)
lemma restrict (k : K) : F p S hB f hs (i p hp k) = i p hp (f k) := by
  obtain ⟨b,rfl⟩ := hp k
  rw [ib,comm,← hs b,ib]
end
end FGP.Collapse
