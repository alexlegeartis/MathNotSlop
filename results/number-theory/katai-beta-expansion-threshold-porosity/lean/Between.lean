import Dynamics
namespace Katai
lemma between_agree {q a b x c : ℝ} {ta tb : Bool}
    (hx : x ∈ agreement q a b ta tb) (ac : a < c) (cb : c < b) (tc : Bool) :
    ∀ n, expansion q a ta x n = expansion q c tc x n := by
  have stepEq (n : ℕ) (e : residual q a ta x n = residual q c tc x n) :
      expansion q a ta x n = expansion q c tc x n := by
    rcases expansion_binary q a ta x n with h|h
    · exact h.trans (digit_of_lt tc (show residual q c tc x n < c by
        rw [← e]; exact lt_of_le_of_lt (common_zero hx h) ac)).symm
    · exact h.trans (digit_of_gt tc (show c < residual q c tc x n by
        rw [← e]; exact lt_of_lt_of_le cb (common_one hx h))).symm
  intro n
  apply stepEq
  induction n with
  | zero => rfl
  | succ n ih =>
    have d := stepEq n ih
    unfold expansion at d
    change q*residual q a ta x n-(digit a ta (residual q a ta x n):ℝ)=q*residual q c tc x n-(digit c tc (residual q c tc x n):ℝ)
    rw [d,ih]
end Katai
