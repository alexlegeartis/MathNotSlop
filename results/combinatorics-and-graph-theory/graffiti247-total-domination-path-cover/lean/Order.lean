import Mathlib.Data.List.Chain
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
namespace BlockOrder
noncomputable section
variable {X : Type} [DecidableEq X] [Fintype X]
def mid (a z : X) := ((Finset.univ.erase a).erase z).toList
def path (a z : X) := a :: (mid a z ++ [z])
@[simp] lemma mem_mid (a z x : X) : x ∈ mid a z ↔ x ≠ z ∧ x ≠ a := by
  simp [mid]
@[simp] lemma mem_path (a z x : X) : x ∈ path a z := by
  by_cases h : x = a
  · simp [path,h]
  by_cases k : x = z <;> simp [path,h,k]
lemma unique_path {a z : X} (h : a ≠ z) : (path a z).Nodup := by
  have hn : (mid a z).Nodup := Finset.nodup_toList _
  simp [path,List.nodup_append,hn,h]
  intro x hx _; exact hx
omit [DecidableEq X] [Fintype X] in
lemma chain_aux (R : X → X → Prop) (z : X) (l : List X) (x : X)
    (nd : (x :: (l ++ [z])).Nodup)
    (first : ∀ y ∈ l, R x y)
    (rest : ∀ u ∈ l, ∀ v, u ≠ v → R u v)
    (endpt : l = [] → R x z) : List.IsChain R (x :: (l ++ [z])) := by
  induction l generalizing x with
  | nil => simp [endpt rfl]
  | cons y ys ih =>
    rw [List.cons_append,List.isChain_cons_cons]
    have hn := (List.nodup_cons.mp nd).2
    have H := rest y (by simp)
    exact ⟨first y (by simp), ih y hn
      (fun v hv => H v (by rintro rfl; exact (List.nodup_cons.mp hn).1 (by simp [hv])))
      (fun u hu => rest u (by simp [hu]))
      (fun _ => H z (by rintro rfl; exact (List.nodup_cons.mp hn).1 (by simp)))⟩
lemma chain (R : X → X → Prop) {a z w : X} (h : a ≠ z)
    (wa : w ≠ a) (wz : w ≠ z)
    (edge : ∀ u v, u ≠ v → u ≠ z → (u ≠ a ∨ v ≠ z) → R u v) :
    (path a z).IsChain R := by
  refine chain_aux R z (mid a z) a (unique_path h) ?_ ?_ ?_
  · intro y hy
    obtain ⟨hz,ha⟩ := (mem_mid _ _ _).mp hy
    exact edge a y ha.symm h (.inr hz)
  · intro u hu v huv
    obtain ⟨hz,ha⟩ := (mem_mid _ _ _).mp hu
    exact edge u v huv hz (.inl ha)
  · intro e
    have hw := (mem_mid a z w).mpr ⟨wz,wa⟩
    simp [e] at hw
end
end BlockOrder
