import Capacity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
open scoped ENNReal
namespace EPPF
lemma paint_pos (w : ℕ → ℝ≥0∞) (hw : Antitone w) (d : ℝ≥0∞) (l : List ℕ) :
    (0 < ∑' f, term w d l f) ↔ capacity w l.length ∨ (0 < d ∧ capacity w (nonsing l)) := by
  rw [← feasible w hw d l]
  simp only [pos_iff_ne_zero, ne_eq, ENNReal.tsum_eq_zero, not_forall]
lemma paint_transfer (w : ℕ → ℝ≥0∞) (hw : Antitone w) (d : ℝ≥0∞)
    {l m : List ℕ} (hk : m.length ≤ l.length) (hn : nonsing m ≤ nonsing l)
    (hl : 0 < ∑' f, term w d l f) : 0 < ∑' f, term w d m f := by
  rw [paint_pos w hw] at hl ⊢
  rcases hl with h|⟨hd,h⟩
  · exact Or.inl (fun i hi => h i (hi.trans_le hk))
  · exact Or.inr ⟨hd,fun i hi => h i (hi.trans_le hn)⟩
end EPPF
