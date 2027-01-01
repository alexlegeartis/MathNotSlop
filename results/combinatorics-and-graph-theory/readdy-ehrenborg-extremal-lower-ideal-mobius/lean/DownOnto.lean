import Down
import StarEdge
open Finset
namespace Readdy
lemma lowerAt_onto {r n : ℕ} {f g : String r n}
    (h : f ≤ g) (hc : starCount f + 1 = starCount g) :
    ∃ p : (↥(stars g)) × Fin r, lowerAt g p = f := by
  obtain ⟨i,hi,hu⟩ := single_new_star h hc.symm
  have hj : i ∈ stars g := (mem_stars g i).mpr (by rw [hu]; simp)
  cases he : f i with
  | star => exact (hi he).elim
  | color c =>
    refine ⟨(⟨i,hj⟩,c), ?_⟩
    change Function.update g i (Symbol.color c) = f
    rw [hu, Function.update_idem, ← he]
    exact Function.update_eq_self _ _
end Readdy
