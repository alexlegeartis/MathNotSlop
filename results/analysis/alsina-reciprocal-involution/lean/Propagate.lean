-- Root agent support I-1710, checked via guarded Desk.
import Core
namespace Alsina
lemma Sol.propagate_product {f} (S : Sol f) (hn : f 1 = 1)
    (base : ∀ x : ℝ, 1 ≤ x → x ≤ 2 → x * f x = 1) :
    ∀ x : ℝ, 0 < x → x * f x = 1 := by
  have step (n : ℕ) : ∀ x : ℝ, 1 ≤ x → x ≤ (n:ℝ)+2 → x * f x = 1 := by
    induction n with
    | zero => simpa using base
    | succ n ih =>
      intro x hx hu
      by_cases h : x ≤ 2
      · exact base x hx h
      push_cast at hu
      let y := x - 1
      have hy : 1 ≤ y := by unfold y; linarith
      have py : 0 < y := zero_lt_one.trans_le hy
      have iy := ih y hy (by unfold y; linarith)
      have fy := S.pos y py
      have ly := S.anti 1 y zero_lt_one hy
      have ib := base (1+f y) (by linarith) (by linarith)
      have eq := S.one_step hn py
      rw [show 1+y=x by unfold y; ring] at eq
      have ex : (1+f y)*f x = f y := by
        rw [show f x = 1-f (1+f y) by linarith,mul_sub,ib];ring
      calc
        x * f x = y * ((1+f y)*f x) := by
          rw [← mul_assoc, mul_add, mul_one, iy, show y+1=x by unfold y; ring]
        _ = 1 := by rw [ex,iy]
  have high (x : ℝ) (hx : 1 ≤ x) : x * f x = 1 := by
    obtain ⟨n,h⟩ := exists_nat_gt x
    exact step n x hx (by linarith)
  intro x hx
  rcases le_total 1 x with h|h
  · exact high x h
  · have H := high (f x) (by rw [← hn]; exact S.anti _ _ hx h)
    rwa [S.inv x hx,mul_comm] at H
end Alsina
