import Maximal
open Finset
open scoped BigOperators Classical
namespace FQ
noncomputable section
variable {α : Type*} [DecidableEq α]

lemma MaxCube.top_origin_unique {X : Finset α} {U : Fam α} {r l : ℕ}
    (h : MaxCube X U r l) {d a b : Finset α} (hd : d.card=r)
    (ha : Cube U a d) (hb : Cube U b d) : a=b := by
  have H (a b : Finset α) (ha : Cube U a d) (hb : Cube U b d) : a⊆b := by
    intro x hxa
    by_contra hxb
    have hxd := disjoint_left.mp ha.1 hxa
    have h0 : (slice0 U x).Shatters d := cube_shatters (cube_s0.mpr ⟨hb,hxb,hxd⟩)
    have h1 : (slice1 U x).Shatters d :=
      cube_shatters (a:=a.erase x) (cube_s1.mpr ⟨by rwa [insert_erase hxa],notMem_erase _ _,hxd⟩)
    have HS : insert x d∈U.shatterer := mem_shatterer.mpr ((weak_s1 U x d hxd).mpr ⟨h0,h1⟩)
    rw [h.weak_eq] at HS
    have Hc := (mem_small.mp HS).2
    rw [card_insert_of_notMem hxd,hd] at Hc
    omega
  exact subset_antisymm (H a b ha hb) (H b a hb ha)

#print axioms MaxCube.top_origin_unique
end
end FQ
