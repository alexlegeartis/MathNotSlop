import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
import Base
namespace ZB
def offsets {n : ℕ} (S : Finset (Fin n)) (a : ℕ) := S.image (fun x => x.val - a)
theorem offsets_normalized {n : ℕ} (S : Finset (Fin n)) (h : S.Nonempty) :
    let a := (S.min' h).val
    let d := (S.max' h).val - a
    offsets S a ⊆ Finset.range (d+1) ∧ 0 ∈ offsets S a ∧ d ∈ offsets S a ∧
    (offsets S a).image (fun t => a+t) = S.image Fin.val ∧
    (offsets S a).card = S.card := by
  dsimp only
  have lo : ∀ x ∈ S, (S.min' h).val ≤ x.val := fun x hx => S.min'_le x hx
  refine ⟨?_, Finset.mem_image.mpr ⟨_, S.min'_mem h, Nat.sub_self _⟩,
    Finset.mem_image.mpr ⟨_, S.max'_mem h, rfl⟩, ?_, ?_⟩
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le_sub_right
      (show x.val ≤ (S.max' h).val from S.le_max' x hx) _))
  · rw [offsets, Finset.image_image]
    exact Finset.image_congr fun x hx => Nat.add_sub_of_le (lo x hx)
  · apply Finset.card_image_iff.mpr
    intro x hx y hy he
    have := lo x hx
    have h' := lo y hy
    change x.val - (S.min' h).val = y.val - (S.min' h).val at he
    apply Fin.ext
    omega
end ZB
