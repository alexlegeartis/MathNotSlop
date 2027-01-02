import Realize
import Table
open Finset
namespace Pouzet

def orbitSetoid {E : Type*} (G : Subgroup (Equiv.Perm E)) : Setoid (Finset E) where
  r S T := ∃ g : G, S.map g.val.toEmbedding=T
  iseqv := by
    refine ⟨?_,?_,?_⟩
    · intro S; refine ⟨1,?_⟩; change S.map (Function.Embedding.refl E)=S; exact map_refl
    · rintro S T ⟨g,rfl⟩
      refine ⟨g⁻¹,?_⟩
      change g.val.finsetCongr.symm (g.val.finsetCongr S) = S
      exact g.val.finsetCongr.symm_apply_apply S
    · rintro S T U ⟨g,rfl⟩ ⟨k,rfl⟩
      refine ⟨k*g,?_⟩
      rw [map_map]; rfl

theorem orbit_hereditary {E : Type*} (G : Subgroup (Equiv.Perm E)) :
    Hereditary (orbitSetoid G) := by
  classical
  let r := orbitSetoid G
  refine ⟨?_,?_⟩
  · rintro S T ⟨g,rfl⟩
    simp
  · rintro S T A ⟨g,rfl⟩
    let e := g.val.finsetCongr
    have H (U : Finset E) : r.r (e U) U := r.symm (show r.r U (e U) from ⟨g,rfl⟩)
    unfold relCount
    apply Finset.card_bij (fun U _ => e U)
    · intro U hu
      exact mem_filter.mpr ⟨mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp (mem_filter.mp hu).1)),r.trans (H U) (mem_filter.mp hu).2⟩
    · intro U hu V hv he; exact e.injective he
    · intro V hv
      have hV : V ⊆ e S := mem_powerset.mp (mem_filter.mp hv).1
      have hU : e.symm V ⊆ S := by
        apply (map_subset_map (f:=g.val.toEmbedding)).mp
        change e (e.symm V) ⊆ e S
        rw [e.apply_symm_apply]; exact hV
      refine ⟨e.symm V,mem_filter.mpr ⟨mem_powerset.mpr hU,?_⟩,e.apply_symm_apply V⟩
      have h' := r.symm (H (e.symm V))
      rw [e.apply_symm_apply] at h'
      exact r.trans h' (mem_filter.mp hv).2

theorem orbit_kernel {n : ℕ} {E : Type*} {G : Subgroup (Equiv.Perm E)} {f : Finset E → FD n}
    (h : OrbitMap G f) : orbitSetoid G = Setoid.ker f := by
  apply Setoid.ext
  intro S T
  exact (h.orbit_iff S T).symm

def ActualOrbitRealized (n m : ℕ) : Prop :=
  ∃ G : Subgroup (Equiv.Perm (Fin m)),
    letI := ageOrder (orbit_hereditary G)
    Nonempty (Quotient (orbitSetoid G) ≃o FD n)

theorem actualOrbit_of_map {n m : ℕ} (H : OrbitRealized n m) : ActualOrbitRealized n m := by
  classical
  obtain ⟨G,f,h⟩ := H
  have ha := orbit_ageMap h
  have eq := orbit_kernel h
  let r := Setoid.ker f
  have C (S A : Finset (Fin m)) : relCount r S A = count f S (f A) := ker_count f S A
  have hh : Hereditary r := ⟨ha.size,by intro S T A he; rw [C,C]; exact ha.counts S T _ he⟩
  have P : ∃ h : Hereditary (Setoid.ker f),
      letI := ageOrder h
      Nonempty (Quotient (Setoid.ker f) ≃o FD n) := by
    exact ⟨hh,by
      letI := ageOrder hh
      refine ⟨{ mapEquiv ha with map_rel_iff' := ?_ }⟩
      intro a b
      refine Quotient.inductionOn₂ a b ?_
      intro A B
      change f A ≤ f B ↔ ageLE r (Quotient.mk r A) (Quotient.mk r B)
      rw [ha.order]
      constructor
      · rintro ⟨U,V,hu,hv,hs⟩; exact ⟨U,V,Quotient.sound hu,Quotient.sound hv,hs⟩
      · rintro ⟨U,V,hu,hv,hs⟩; exact ⟨U,V,Quotient.exact hu,Quotient.exact hv,hs⟩⟩
  refine ⟨G,?_⟩
  have P' : ∃ h : Hereditary (orbitSetoid G),
      letI := ageOrder h
      Nonempty (Quotient (orbitSetoid G) ≃o FD n) := by rwa [eq]
  obtain ⟨h',e'⟩ := P'
  exact e'

theorem age_of_actualOrbit {n m : ℕ} (H : ActualOrbitRealized n m) : AgeRealized n (Fin m) := by
  obtain ⟨G,e⟩ := H
  exact ⟨orbitSetoid G,orbit_hereditary G,e⟩

theorem small_realized {n m : ℕ} {f : Finset (Fin m) → Finset (B n)} (h : SmallCert f) :
    OrbitRealized n m := by
  classical
  refine ⟨groupSmall m,small_map h,small_onto h,?_,?_⟩
  · intro S T
    exact (Subtype.ext_iff.trans (small_orbit h S T))
  · intro S T
    exact small_order h S T

theorem small_orbits (n : ℕ) (hn : n≤2) : OrbitRealized n (2^n) := by
  obtain rfl|rfl|rfl : n=0 ∨ n=1 ∨ n=2 := by omega
  · exact small_realized cert0
  · exact small_realized cert1
  · exact small_realized cert2
end Pouzet
