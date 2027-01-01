import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace Larman
noncomputable section
def evenP (A B C D E F G H I eps t : ℝ) : ℝ :=
  let W := 15/16-t^2-t^4
  let U := (A*t+B)^2+(D*t+E)^2
  let V := 2*(C*(A*t+B)+F*(D*t+E))
  let M := C^2+F^2
  U+M*W+(eps-A*t-B)^2+C^2*W+(G*t+H)^2+I^2*W-1+(U+M*W)^2+V^2*W

set_option maxHeartbeats 3200000 in
lemma kill8 (a b c d e f g h q m : ℝ)
    (H : ∀ t : ℝ, |t| < 1/2 →
      q*t^4+a*t^2+b*t+c+(d*t^2+e*t+f-m*t^4)^2+(g*t+h)^2*(15/16-t^2-t^4) = 0)
    : m=0 := by
  have E : m^2=0 := by
    linear_combination (100000000/40320 : ℝ) * (H (-4/10) (by norm_num)
      - 8 * H (-3/10) (by norm_num) + 28 * H (-2/10) (by norm_num)
      - 56 * H (-1/10) (by norm_num) + 70 * H 0 (by norm_num)
      - 56 * H (1/10) (by norm_num) + 28 * H (2/10) (by norm_num)
      - 8 * H (3/10) (by norm_num) + H (4/10) (by norm_num))
  nlinarith
set_option maxHeartbeats 1600000 in
lemma even8 (A B C D E F G H I eps : ℝ)
    (p : ∀ t : ℝ, |t| < 1/2 → evenP A B C D E F G H I eps t=0) :
    C^2+F^2=0 := by
  let m := C^2+F^2
  let r := m+C^2+I^2
  apply kill8 (A^2+D^2+A^2+G^2-r) (2*A*B+2*D*E-2*A*(eps-B)+2*G*H)
    (B^2+E^2+(eps-B)^2+H^2-1+r*(15/16))
    (A^2+D^2-m) (2*A*B+2*D*E) (B^2+E^2+m*(15/16))
    (2*(C*A+F*D)) (2*(C*B+F*E)) (-r)
  intro t ht
  rw [← p t ht]
  unfold evenP r m
  ring

set_option maxHeartbeats 1600000 in
lemma even4 (A B D E H eps : ℝ)
    (p : ∀ t : ℝ, |t| < 1/2 → evenP A B 0 D E 0 0 H 1 eps t=0) :
    (A^2+D^2)^2-1=0 := by
  unfold evenP at p
  linear_combination (10000/24 : ℝ) * (p (-2/10) (by norm_num)
    - 4 * p (-1/10) (by norm_num) + 6 * p 0 (by norm_num)
    - 4 * p (1/10) (by norm_num) + p (2/10) (by norm_num))
end
end Larman
