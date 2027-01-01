import Choose
import Contract
import Extinct
namespace DK
open Set MeasureTheory
open scoped Classical
lemma contraction_iterates (p : Params) (H : ℕ) (hH : 1≤H)
 (hd : p.d=1/(16*(H:ℝ))) (hK : 100000000≤p.ε*(16*(H:ℝ))^2) :
 ∀ n : ℕ, count p true 0 (n*(2*(16*H)^2)) {0}≤(1/2:ℝ)^n := by
 let T := 2*(16*H)^2
 have h : count p true 0 T {0} ≤ 1/2 := first_moment_contract p H hH hd hK
 intro n
 induction n with
 | zero => simp [count_init]
 | succ n ih =>
   rw [Nat.succ_mul,pow_succ]
   exact (single_semigroup p true (n*T) T).trans
      (mul_le_mul ih h (count_nn _ _ _ _ _) (pow_nonneg (by norm_num : (0:ℝ)≤1/2) n))
lemma selected_extinction {ε : ℝ} (he : 0 < ε) (hs : ε ≤ 1/(80000:ℝ)^2) :
 ∃ p : Params, p.ε = ε ∧ Real.sqrt ε / 160000 ≤ (1-ε)*(1+p.d)/2-1/2 ∧
    (1-ε)*(1+p.d)/2 ≤ 1-ε ∧ P p forever = 0 := by
 obtain ⟨p,H,hH,ep,hd,hK,lo,hi⟩ := choice_window he hs
 exact ⟨p,ep,lo,hi,extinction p (2*(16*H)^2) (contraction_iterates p H hH hd hK)⟩
end DK
