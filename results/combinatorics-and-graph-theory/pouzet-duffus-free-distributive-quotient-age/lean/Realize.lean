import Core
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Setoid.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
open Finset
namespace Pouzet

noncomputable def relCount {E : Type*} (r : Setoid (Finset E)) (S A : Finset E) : ℕ := by
  classical exact (S.powerset.filter fun T => r.r T A).card

structure Hereditary {E : Type*} (r : Setoid (Finset E)) : Prop where
  size : ∀ S T, r.r S T → S.card = T.card
  counts : ∀ S T A, r.r S T → relCount r S A = relCount r T A

def ageLE {E : Type*} (r : Setoid (Finset E)) (a b : Quotient r) : Prop :=
  ∃ S T : Finset E, Quotient.mk r S = a ∧ Quotient.mk r T = b ∧ S ⊆ T

theorem relCount_pos {E : Type*} (r : Setoid (Finset E)) (S A : Finset E) :
    0 < relCount r S A ↔ ∃ U ⊆ S, r.r U A := by
  classical
  unfold relCount
  rw [card_pos]
  constructor
  · rintro ⟨U,hu⟩
    exact ⟨U,mem_powerset.mp (mem_filter.mp hu).1,(mem_filter.mp hu).2⟩
  · rintro ⟨U,hu,h⟩
    exact ⟨U,mem_filter.mpr ⟨mem_powerset.mpr hu,h⟩⟩

theorem ageLE_rep {E : Type*} {r : Setoid (Finset E)} (h : Hereditary r) (S T : Finset E) :
    ageLE r (Quotient.mk r S) (Quotient.mk r T) ↔ ∃ U ⊆ T, r.r U S := by
  constructor
  · rintro ⟨A,B,ha,hb,hab⟩
    have H := (relCount_pos r B S).mpr ⟨A,hab,Quotient.exact ha⟩
    rw [h.counts B T S (Quotient.exact hb)] at H
    exact (relCount_pos r T S).mp H
  · rintro ⟨U,hu,hr⟩
    exact ⟨U,T,Quotient.sound hr,rfl,hu⟩

@[instance_reducible] def ageOrder {E : Type*} {r : Setoid (Finset E)} (h : Hereditary r) :
    PartialOrder (Quotient r) where
  le := ageLE r
  le_refl := by intro a; refine Quotient.inductionOn a ?_; intro A; exact ⟨A,A,rfl,rfl,Subset.rfl⟩
  le_trans := by
    intro a b c
    revert a b
    refine Quotient.inductionOn c ?_
    intro C a b
    revert a
    refine Quotient.inductionOn b ?_
    intro B a
    refine Quotient.inductionOn a ?_
    intro A l1 l2
    obtain ⟨V,hV,eV⟩ := (ageLE_rep h B C).mp l2
    have l : ageLE r (Quotient.mk r A) (Quotient.mk r V) := by
      rwa [Quotient.sound eV]
    obtain ⟨U,hU,eU⟩ := (ageLE_rep h A V).mp l
    exact (ageLE_rep h A C).mpr ⟨U,hU.trans hV,eU⟩
  le_antisymm := by
    intro a b
    revert a
    refine Quotient.inductionOn b ?_
    intro B a
    refine Quotient.inductionOn a ?_
    intro A l1 l2
    obtain ⟨U,hu,eu⟩ := (ageLE_rep h A B).mp l1
    obtain ⟨V,hv,ev⟩ := (ageLE_rep h B A).mp l2
    have e1 := h.size U A eu
    have e2 := h.size V B ev
    have hc := card_le_card hv
    have equ : U=B := eq_of_subset_of_card_le hu (by omega)
    rw [equ] at eu
    exact (Quotient.sound eu).symm

def AgeRealized (n : ℕ) (E : Type*) : Prop :=
  ∃ r : Setoid (Finset E), ∃ h : Hereditary r,
    letI := ageOrder h
    Nonempty (Quotient r ≃o FD n)

theorem ageMap_of_realized {n} {E : Type*} (H : AgeRealized n E) :
    ∃ f : Finset E → FD n, AgeMap f := by
  classical
  obtain ⟨r,h,Hq⟩ := H
  letI := ageOrder h
  obtain ⟨e⟩ := Hq
  let f : Finset E → FD n := fun S => e (Quotient.mk r S)
  have he (S T : Finset E) : f S=f T ↔ r.r S T :=
    ⟨fun h => Quotient.exact (e.injective h),fun h => congrArg e (Quotient.sound h)⟩
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro I; obtain ⟨q,hq⟩ := e.surjective I
    obtain ⟨S,rfl⟩ := Quotient.exists_rep q
    exact ⟨S,hq⟩
  · intro S T hh; exact h.size S T ((he S T).mp hh)
  · intro S T I hh
    obtain ⟨q,hq⟩ := e.surjective I
    obtain ⟨A,rfl⟩ := Quotient.exists_rep q
    change f A = I at hq
    have cnt (S : Finset E) : count f S I = relCount r S A := by
      unfold count relCount
      congr 1
      ext U
      rw [mem_filter,mem_filter,← hq,he U A]
    rw [cnt,cnt]
    exact h.counts S T A ((he S T).mp hh)
  · intro S T
    rw [show f S≤f T ↔ ageLE r (Quotient.mk r S) (Quotient.mk r T) from e.map_rel_iff]
    constructor
    · rintro ⟨U,V,hu,hv,hs⟩
      exact ⟨U,V,congrArg e hu,congrArg e hv,hs⟩
    · rintro ⟨U,V,hu,hv,hs⟩
      exact ⟨U,V,e.injective hu,e.injective hv,hs⟩

noncomputable def mapEquiv {n} {E : Type*} {f : Finset E → FD n} (h : AgeMap f) :
    Quotient (Setoid.ker f) ≃ FD n :=
  Equiv.ofBijective (Quotient.lift f fun a b he => he)
    ⟨by
      intro a b; revert a; refine Quotient.inductionOn b ?_
      intro B a; refine Quotient.inductionOn a ?_
      intro A he; exact Quotient.sound he,
      by intro I; obtain ⟨S,rfl⟩ := h.onto I; exact ⟨Quotient.mk _ S,rfl⟩⟩

theorem ker_count {n} {E : Type*} (f : Finset E → FD n) (S A : Finset E) :
    relCount (Setoid.ker f) S A = count f S (f A) := by
  classical
  unfold relCount count
  congr 1
  ext U
  simp only [mem_filter]
  rfl

theorem realized_of_ageMap {n} {E : Type*} {f : Finset E → FD n} (h : AgeMap f) :
    AgeRealized n E := by
  classical
  let r := Setoid.ker f
  have C (S A : Finset E) : relCount r S A = count f S (f A) := ker_count f S A
  have hh : Hereditary r := ⟨h.size, by
    intro S T A he; rw [C,C]; exact h.counts S T _ he⟩
  refine ⟨r,hh,?_⟩
  letI := ageOrder hh
  refine ⟨{ mapEquiv h with map_rel_iff' := ?_ }⟩
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro A B
  change f A ≤ f B ↔ ageLE r (Quotient.mk r A) (Quotient.mk r B)
  rw [h.order]
  constructor
  · rintro ⟨U,V,hu,hv,hs⟩; exact ⟨U,V,Quotient.sound hu,Quotient.sound hv,hs⟩
  · rintro ⟨U,V,hu,hv,hs⟩; exact ⟨U,V,Quotient.exact hu,Quotient.exact hv,hs⟩

structure OrbitMap {E : Type*} {n} (G : Subgroup (Equiv.Perm E)) (f : Finset E → FD n) : Prop where
  onto : Function.Surjective f
  orbit_iff : ∀ S T, f S=f T ↔ ∃ g : G, S.map g.val.toEmbedding=T
  order : ∀ S T, f S≤f T ↔ ∃ g : G, S.map g.val.toEmbedding ⊆ T

theorem orbit_ageMap {n} {E : Type*} {G : Subgroup (Equiv.Perm E)} {f : Finset E → FD n}
    (h : OrbitMap G f) : AgeMap f := by
  classical
  have inv (g : G) (U : Finset E) : f (U.map g.val.toEmbedding)=f U :=
    ((h.orbit_iff U _).mpr ⟨g,rfl⟩).symm
  refine ⟨h.onto,?_,?_,?_⟩
  · intro S T he
    obtain ⟨g,rfl⟩ := (h.orbit_iff S T).mp he
    simp
  · intro S T I he
    obtain ⟨g,rfl⟩ := (h.orbit_iff S T).mp he
    let e := g.val.finsetCongr
    unfold count
    apply Finset.card_bij (fun U _ => e U)
    · intro U hu
      exact mem_filter.mpr ⟨mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp (mem_filter.mp hu).1)),by rw [show e U = U.map g.val.toEmbedding from rfl,inv]; exact (mem_filter.mp hu).2⟩
    · intro U hU V hV he; exact e.injective he
    · intro V hv
      have hV : V ⊆ e S := mem_powerset.mp (mem_filter.mp hv).1
      have hU : e.symm V ⊆ S := by
        apply (map_subset_map (f:=g.val.toEmbedding)).mp
        change e (e.symm V) ⊆ e S
        rw [e.apply_symm_apply]; exact hV
      refine ⟨e.symm V,mem_filter.mpr ⟨mem_powerset.mpr hU,?_⟩,e.apply_symm_apply V⟩
      rw [← inv g (e.symm V)]
      change f (e (e.symm V)) = I
      rw [e.apply_symm_apply]
      exact (mem_filter.mp hv).2
  · intro S T
    rw [h.order]
    constructor
    · rintro ⟨g,hg⟩
      exact ⟨S.map g.val.toEmbedding,T,inv g S,rfl,hg⟩
    · rintro ⟨U,V,hu,hv,hs⟩
      obtain ⟨g,hg⟩ := (h.orbit_iff S U).mp hu.symm
      obtain ⟨k,hk⟩ := (h.orbit_iff V T).mp hv
      refine ⟨k*g,?_⟩
      rw [← hk]
      have he : S.map (k*g : G).val.toEmbedding = (S.map g.val.toEmbedding).map k.val.toEmbedding := by
        rw [map_map]; rfl
      rw [he,hg]
      exact map_subset_map.mpr hs

def OrbitRealized (n m : ℕ) : Prop :=
  ∃ G : Subgroup (Equiv.Perm (Fin m)), ∃ f : Finset (Fin m) → FD n, OrbitMap G f
end Pouzet
