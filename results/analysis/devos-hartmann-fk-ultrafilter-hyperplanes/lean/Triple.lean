import Binary
import Mathlib.Tactic
open Filter Set Topology
namespace FKHyper
private def leftBit (b : Bool) (t : Fin 3) : Bool := if t.val = 0 then !b else b
private def rightBit (b : Bool) (t : Fin 3) : Bool := if t.val = 1 then !b else b
private def lastBit (b : Bool) (t : Fin 3) : Bool := if t.val = 2 then b else !b

private lemma tri_pull (D : Set Bits) (hD : D ∈ residual Bits)
    (v : Bits) (f : Bool → Fin 3 → Bool) (hs : ∀ b, Function.Surjective (f b)) :
    ∀ᶠ t : ℕ → Fin 3 in residual (ℕ → Fin 3), (fun i => f (v i) (t i)) ∈ D := by
  let g : (ℕ → Fin 3) → Bits := Pi.map (fun i => f (v i))
  have ho : IsOpenMap g := by
    refine IsOpenMap.piMap (f := fun i : ℕ => f (v i)) ?_ (Eventually.of_forall fun i => hs _)
    intro i s _
    exact isOpen_discrete _
  have hc : Continuous g := by
    apply continuous_pi
    intro i
    exact (continuous_of_discreteTopology (f := f (v i))).comp
      (continuous_apply i (A := fun _ : ℕ => Fin 3))
  exact tendsto_residual_of_isOpenMap hc ho hD

lemma binary_triple {D : Set Bits} (hD : D ∈ residual Bits) (v : Bits) :
    ∃ x ∈ D, ∃ y ∈ D, ∃ z ∈ D, binary x + binary y - binary z = binary v := by
  have a : ∀ b, Function.Surjective (leftBit b) := by
    intro b c; cases b <;> cases c <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩
  have b : ∀ b, Function.Surjective (rightBit b) := by
    intro b c; cases b <;> cases c <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩
  have c : ∀ b, Function.Surjective (lastBit b) := by
    intro b c; cases b <;> cases c <;> first | exact ⟨0,rfl⟩ | exact ⟨2,rfl⟩
  letI : CompactSpace (Fin 3) := ⟨(Set.toFinite Set.univ).isCompact⟩
  have hh : {t : ℕ → Fin 3 | (fun i => leftBit (v i) (t i)) ∈ D ∧
      (fun i => rightBit (v i) (t i)) ∈ D ∧ (fun i => lastBit (v i) (t i)) ∈ D} ∈ residual _ :=
    (tri_pull D hD v _ a).and ((tri_pull D hD v _ b).and (tri_pull D hD v _ c))
  obtain ⟨t,ht,hu,hw⟩ := (dense_of_mem_residual hh).nonempty
  refine ⟨_,ht,_,hu,_,hw,?_⟩
  ext i : 1
  change valBit (leftBit (v i) (t i)) + valBit (rightBit (v i) (t i)) -
    valBit (lastBit (v i) (t i)) = valBit (v i)
  generalize v i = u
  generalize t i = j
  cases u <;> fin_cases j <;> norm_num [valBit,leftBit,rightBit,lastBit]
end FKHyper
