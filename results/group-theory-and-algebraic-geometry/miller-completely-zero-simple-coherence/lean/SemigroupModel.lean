import Intrinsic
import Mathlib.Algebra.Group.WithOne.Defs

namespace Miller
universe u v
variable {S : Type u} [Semigroup S]
variable {M : Type v} [Monoid M]

/-- An arbitrary semigroup with an absorbing zero. -/
structure ZeroData (S : Type u) [Semigroup S] where
  zero : S
  zero_mul : ∀ t : S,zero*t=zero
  mul_zero : ∀ t : S,t*zero=zero

def RIdealS (J : Set S) : Prop := ∀ a∈J,∀ t : S,a*t∈J
def LIdealS (J : Set S) : Prop := ∀ a∈J,∀ t : S,t*a∈J
def NonzeroS (Z : ZeroData S) (J : Set S) : Prop := ∃ a∈J,a≠Z.zero

/-- Literal standard ideal definition on the underlying semigroup,
with the nonzero-square convention of 0-simplicity. -/
structure CZeroSimple (Z : ZeroData S) : Prop where
  square_nonzero : ∃ a b : S,a*b≠Z.zero
  simple : ∀ J : Set S,RIdealS J → LIdealS J → NonzeroS Z J → J=Set.univ
  minRight : ∃ R : Set S,RIdealS R ∧ NonzeroS Z R ∧
    ∀ J : Set S,RIdealS J → J⊆R → NonzeroS Z J → J=R
  minLeft : ∃ L : Set S,LIdealS L ∧ NonzeroS Z L ∧
    ∀ J : Set S,LIdealS J → J⊆L → NonzeroS Z J → J=L

/-- Embedding into the original-semigroup part of S^1. -/
structure CoreEmbedding (Z : ZeroData S) (D : CoreData M) where
  f : S→M
  inj : Function.Injective f
  mul : ∀ a b : S,f (a*b)=f a*f b
  range_eq : Set.range f=D.carrier
  zero : f Z.zero=D.zero

variable {Z : ZeroData S} {D : CoreData M} (E : CoreEmbedding Z D)

theorem CoreEmbedding.mem (a : S) : E.f a∈D.carrier :=
  E.range_eq ▸ Set.mem_range_self a

theorem CoreEmbedding.unpack (a : M) (ha : a∈D.carrier) : ∃ s : S,E.f s=a :=
  by
    have H : a∈Set.range E.f := E.range_eq.symm ▸ ha
    exact H

theorem CoreEmbedding.image_right {J : Set S} (h : RIdealS J) :
    RightIdeal D (E.f '' J) := by
  refine ⟨?_,?_⟩
  · rintro a ⟨s,_,rfl⟩; exact E.mem s
  · rintro a ⟨s,hs,rfl⟩ t
    classical
    by_cases ht : t∈D.carrier
    · obtain ⟨v,rfl⟩ := E.unpack t ht
      exact ⟨s*v,h s hs v,E.mul s v⟩
    · rw [D.outside_eq_one t ht,mul_one]
      exact ⟨s,hs,rfl⟩

theorem CoreEmbedding.image_left {J : Set S} (h : LIdealS J) :
    LeftIdeal D (E.f '' J) := by
  refine ⟨?_,?_⟩
  · rintro a ⟨s,_,rfl⟩; exact E.mem s
  · rintro a ⟨s,hs,rfl⟩ t
    classical
    by_cases ht : t∈D.carrier
    · obtain ⟨v,rfl⟩ := E.unpack t ht
      exact ⟨v*s,h s hs v,E.mul v s⟩
    · rw [D.outside_eq_one t ht,one_mul]
      exact ⟨s,hs,rfl⟩

theorem CoreEmbedding.preimage_right {J : Set M} (h : RightIdeal D J) :
    RIdealS (E.f ⁻¹' J) := by
  intro a ha t
  change E.f (a*t)∈J
  rw [E.mul]
  exact h.2 _ ha _

theorem CoreEmbedding.preimage_left {J : Set M} (h : LeftIdeal D J) :
    LIdealS (E.f ⁻¹' J) := by
  intro a ha t
  change E.f (t*a)∈J
  rw [E.mul]
  exact h.2 _ ha _

theorem CoreEmbedding.image_nonzero {J : Set S} (h : NonzeroS Z J) :
    Nonzero D (E.f '' J) := by
  obtain ⟨a,ha,hne⟩ := h
  exact ⟨E.f a,⟨a,ha,rfl⟩,fun h=>hne (E.inj (h.trans E.zero.symm))⟩

theorem CoreEmbedding.preimage_nonzero {J : Set M}
    (hJ : J⊆D.carrier) (h : Nonzero D J) : NonzeroS Z (E.f ⁻¹' J) := by
  obtain ⟨a,ha,hne⟩ := h
  obtain ⟨s,rfl⟩ := E.unpack a (hJ ha)
  exact ⟨s,ha,fun H=>hne (by rw [H,E.zero])⟩

theorem CoreEmbedding.image_preimage {J : Set M} (hJ : J⊆D.carrier) :
    E.f '' (E.f ⁻¹' J)=J := by
  ext a
  constructor
  · rintro ⟨s,hs,rfl⟩; exact hs
  · intro ha
    obtain ⟨s,hs⟩ := E.unpack a (hJ ha)
    exact ⟨s,by change E.f s∈J; rwa [hs],hs⟩

theorem CoreEmbedding.preimage_subset {J : Set M} {R : Set S}
    (h : J⊆E.f '' R) : E.f ⁻¹' J⊆R := by
  intro s hs
  obtain ⟨r,hr,he⟩ := h hs
  exact (E.inj he) ▸ hr

theorem CoreEmbedding.transfer_min
    (PS : Set S→Prop) (PM : Set M→Prop)
    (hi : ∀ J, PS J → PM (E.f '' J))
    (hp : ∀ J, PM J → PS (E.f ⁻¹' J))
    (hc : ∀ J, PM J → J⊆D.carrier)
    (hmin : ∃ R : Set S,PS R ∧ NonzeroS Z R ∧
      ∀ J,PS J → J⊆R → NonzeroS Z J → J=R) :
    ∃ R : Set M,PM R ∧ Nonzero D R ∧
      ∀ J,PM J → J⊆R → Nonzero D J → J=R := by
  obtain ⟨R,hR,hn,hRmin⟩ := hmin
  refine ⟨E.f '' R,hi R hR,E.image_nonzero hn,?_⟩
  intro J hJ hJR hJn
  have H := hRmin (E.f ⁻¹' J) (hp J hJ) (E.preimage_subset hJR)
    (E.preimage_nonzero (hc J hJ) hJn)
  rw [←H,E.image_preimage (hc J hJ)]

include E in
theorem CoreEmbedding.transfer (H : CZeroSimple Z) : CompletelyZeroSimple D := by
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨a,b,h⟩ := H.square_nonzero
    refine ⟨E.f a,E.mem a,E.f b,E.mem b,?_⟩
    intro he
    exact h (E.inj ((E.mul a b).trans (he.trans E.zero.symm)))
  · intro J hR hL hn
    have Hs := H.simple (E.f ⁻¹' J) (E.preimage_right hR) (E.preimage_left hL)
      (E.preimage_nonzero hR.1 hn)
    calc
      J = E.f '' (E.f ⁻¹' J) := (E.image_preimage hR.1).symm
      _ = D.carrier := by rw [Hs,Set.image_univ,E.range_eq]
  · exact E.transfer_min RIdealS (RightIdeal D) (fun _=>E.image_right)
      (fun _=>E.preimage_right) (fun _ h=>h.1) H.minRight
  · exact E.transfer_min LIdealS (LeftIdeal D) (fun _=>E.image_left)
      (fun _=>E.preimage_left) (fun _ h=>h.1) H.minLeft

/-- Actual Mathlib identity adjunction, not just a representation
condition. Every original point is a coe, the new unit is not a coe. -/
def adjoinedData (Z : ZeroData S) : CoreData (WithOne S) where
  zero := (Z.zero : WithOne S)
  zero_mul := by
    intro t; cases t using WithOne.recOneCoe with
    | one => simp
    | coe s => rw [←WithOne.coe_mul,Z.zero_mul]
  mul_zero := by
    intro t; cases t using WithOne.recOneCoe with
    | one => simp
    | coe s => rw [←WithOne.coe_mul,Z.mul_zero]
  newTop := True
  zero_core := by rintro ⟨_,h⟩; exact WithOne.coe_ne_one h
  no_top := by
    intro _ a t ha
    obtain ⟨v,rfl⟩ := WithOne.ne_one_iff_exists.mp ha
    cases t using WithOne.recOneCoe with
    | one => simpa only [mul_one] using ha
    | coe w => rw [←WithOne.coe_mul]; exact WithOne.coe_ne_one

def adjoinedEmbedding (Z : ZeroData S) : CoreEmbedding Z (adjoinedData Z) where
  f := WithOne.coe
  inj := WithOne.coe_injective
  mul := WithOne.coe_mul
  range_eq := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      rintro ⟨_,h⟩; exact WithOne.coe_ne_one h
    · intro h
      exact WithOne.ne_one_iff_exists.mp (fun he=>h ⟨trivial,he⟩)
  zero := rfl

section Existing
variable {N : Type u} [Monoid N] (Z : ZeroData N)

def existingData : CoreData N where
  zero := Z.zero
  zero_mul := Z.zero_mul
  mul_zero := Z.mul_zero
  newTop := False
  zero_core := by simp
  no_top := by intro hf; exact False.elim hf

def existingEmbedding : CoreEmbedding Z (existingData Z) where
  f := id
  inj := fun _ _ h=>h
  mul := fun _ _=>rfl
  range_eq := by ext a; simp [CoreData.carrier,existingData]
  zero := rfl

end Existing

end Miller
