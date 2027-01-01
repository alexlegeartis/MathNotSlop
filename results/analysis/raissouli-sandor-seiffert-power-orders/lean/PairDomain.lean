import Core
open Set
namespace Seiffert
lemma pair_iff (f g : ℝ → ℝ) :
    (∀ x y : ℝ, 0 < x → 0 < y → x ≠ y →
      ((x+y)/2)*f (|x-y|/(x+y)) < ((x+y)/2)*g (|x-y|/(x+y))) ↔
      ∀ t ∈ Ioo (0:ℝ) 1, f t < g t := by
  constructor
  · intro h t ht
    obtain ⟨hl,hu⟩ := ht
    have H := h (1+t) (1-t) (by linarith) (by linarith) (by intro e; linarith)
    rw [show 1+t+(1-t)=2 by ring, show 1+t-(1-t)=2*t by ring,
      abs_of_pos (by positivity : 0 < 2*t), show 2*t/2=t by ring] at H
    norm_num at H; exact H
  · intro h x y hx hy hn
    have hs : 0 < x+y := by linarith
    have ht : |x-y|/(x+y) ∈ Ioo (0:ℝ) 1 := by
      exact ⟨div_pos (abs_pos.mpr (sub_ne_zero.mpr hn)) hs,
        (div_lt_one hs).mpr (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
    exact mul_lt_mul_of_pos_left (h _ ht) (by positivity)
end Seiffert
