import Circle
namespace Interp
noncomputable section
open Finset
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E}
def revD (d : Dart E) : Dart E := (d.1,!d.2)
/-- Consecutive, including the wrap from the last entry to the first. -/
def followsD (l : List (Dart E)) (d e : Dart E) : Prop :=
  ∃ P Q, l = P ++ (d :: Q) ∧ (Q ++ P).headD d = e
def faceArc (R : Rotation G) (d e : Dart E) : Prop :=
  followsD (R.lists (G.atv (revD d))) (revD d) e
def sideArc (R : Rotation G) (C : Circle G) (d e : Dart E) : Prop :=
  faceArc R d e ∨ (d.1 ∉ C.edges ∧ revD d = e)
def orbitD (r : Dart E → Dart E → Prop) (d : Dart E) : Finset (Dart E) := by
  classical
  exact univ.filter (fun e => Relation.EqvGen r d e)
def faceSet (R : Rotation G) (D : Finset (Dart E)) := D.image (orbitD (faceArc R))
def sideD (R : Rotation G) (C : Circle G) (d : Dart E) := orbitD (sideArc R C) d
def sideV (R : Rotation G) (C : Circle G) (d : Dart E) := (sideD R C d).image G.atv
def sideE (R : Rotation G) (C : Circle G) (d : Dart E) := (sideD R C d).image Prod.fst
def sideF (R : Rotation G) (C : Circle G) (d : Dart E) := faceSet R (sideD R C d)
def sepD (R : Rotation G) (C : Circle G) : Prop :=
  ∃ d e, sideD R C d ≠ sideD R C e
/-- A nonseparating cut has two boundary circles, so do not use the
closed-side Euler test in that case. -/
def essentialD (R : Rotation G) (C : Circle G) : Prop :=
  sepD R C → ∀ d, (sideV R C d).card + (sideF R C d).card ≠ (sideE R C d).card + 1
def genusD (R : Rotation G) : ℕ :=
  (2 + Fintype.card E - (Fintype.card V + (faceSet R univ).card)) / 2
@[simp] lemma orbitD_mem (r : Dart E → Dart E → Prop) (d e : Dart E) :
    e ∈ orbitD r d ↔ Relation.EqvGen r d e := by
  classical
  simp [orbitD]
lemma arc_side (R : Rotation G) (C : Circle G) {d e : Dart E} (h : faceArc R d e) :
    e ∈ sideD R C d :=
  (orbitD_mem _ _ _).mpr (.rel _ _ (Or.inl h))
lemma across_side (R : Rotation G) (C : Circle G) {d : Dart E} (h : d.1 ∉ C.edges) :
    revD d ∈ sideD R C d :=
  (orbitD_mem _ _ _).mpr (.rel _ _ (Or.inr ⟨h,rfl⟩))
end
end Interp
