import SideReach
import Cut
import Rank
import Mathlib.LinearAlgebra.Dimension.Constructions
namespace Interp
noncomputable section
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph V E}
abbrev HomCoords (n : ℕ) := Fin n → K
structure HomologyData (R : Rotation G) where
  p : Cyc G →ₗ[K] HomCoords (2 * genusD R)
  onto : Function.Surjective p
  J : Pairing (HomCoords (2 * genusD R))
  perfect : Function.Injective J
  pull : ∀ x y, B G R x y = J (p x) (p y)
  separates : ∀ C : Circle G, p C.cyc = 0 ↔ sepD R C
  inclusion : ∀ C : Circle G, sepD R C → ∀ d,
    (sideV R C d).card + (sideF R C d).card ≠ (sideE R C d).card + 1 →
    ∃ n : ℕ, 0 < n ∧ ∃ j : HomCoords n →ₗ[K] HomCoords (2 * genusD R),
      Function.Injective j ∧ LinearMap.range j ≤ Submodule.map p (sideSpan G (sideV R C d))
namespace HomologyData
variable {R : Rotation G} (H : HomologyData R)
lemma row_zero (x : Cyc G) : B G R x = 0 ↔ H.p x = 0 := by
  constructor
  · intro h
    apply H.perfect
    rw [map_zero]
    apply LinearMap.ext
    intro y
    obtain ⟨z,hz⟩ := H.onto y
    rw [←hz,←H.pull,h]; rfl
  intro h
  ext y
  rw [H.pull,h,map_zero]; rfl
include H in
lemma rank_eq : rnk (B G R) = 2 * genusD R := by
  have he : LinearMap.ker (B G R) = LinearMap.ker H.p := by
    ext x
    simp only [LinearMap.mem_ker,H.row_zero]
  have h := (B G R).finrank_range_add_finrank_ker
  rw [he,←H.p.finrank_range_add_finrank_ker] at h
  have t := Nat.add_right_cancel h
  rw [LinearMap.range_eq_top.mpr H.onto,finrank_top] at t
  simpa [rnk,HomCoords] using t
include H in
lemma row_nonzero_essential (C : Circle G) (hc : B G R C.cyc ≠ 0) : essentialD R C := by
  intro hs
  exact (hc ((H.row_zero _).mpr ((H.separates C).mpr hs))).elim
include H in
lemma nontrivial_side (C : Circle G) (hs : sepD R C) (he : essentialD R C) (d : Dart E) :
    ¬ sideSpan G (sideV R C d) ≤ LinearMap.ker (B G R) := by
  obtain ⟨n,hn,j,hj,hi⟩ := H.inclusion C hs d (he hs d)
  let u : HomCoords n := fun _ => 1
  obtain ⟨x,hx,h⟩ := hi (show j u ∈ LinearMap.range j from ⟨u,rfl⟩)
  intro hbad
  have z := (H.row_zero x).mp (LinearMap.mem_ker.mp (hbad hx))
  have hu : u = 0 := hj (by rw [←h,z,map_zero])
  have bad := congrFun hu (⟨0,hn⟩ : Fin n)
  exact one_ne_zero bad
include H in
theorem replace_pair (A D : Circle G) (ha : essentialD R A) (hd : essentialD R D)
    (dis : Disjoint A.sites D.sites) :
    ∃ X Y : Circle G, Disjoint X.sites Y.sites ∧ B G R X.cyc ≠ 0 ∧ B G R Y.cyc ≠ 0 := by
  refine twoCircles (B G R) (essentialD R) ?_ A D ha hd dis
  intro C he hz
  have hs := (H.separates C).mp ((H.row_zero _).mp hz)
  obtain ⟨d,e,hne⟩ := hs
  have hs : sepD R C := ⟨d,e,hne⟩
  exact ⟨_,_,H.nontrivial_side C hs he d,H.nontrivial_side C hs he e,cut_disjoint R C d e hne⟩
end HomologyData
end
end Interp
