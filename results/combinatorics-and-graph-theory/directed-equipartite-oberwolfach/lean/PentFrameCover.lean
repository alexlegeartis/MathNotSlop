import PentFrameInv
import PentFrameHitL
import PentFrameHitR
namespace Oberwolfach.PentFrame
theorem hhit : ∀ x y:V, E x y → S (lookup x y) x ∧ next (lookup x y) x=y := by
  intro x y he
  by_cases h : x.val<53
  · exact hhitL x y h he
  · exact hhitR x y (Nat.le_of_not_gt h) he
end Oberwolfach.PentFrame
