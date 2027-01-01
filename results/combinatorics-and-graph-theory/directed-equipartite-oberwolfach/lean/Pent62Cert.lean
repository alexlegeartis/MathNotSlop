import Pent62Data
import Mathlib.Tactic.FinCases
import Five
open Function
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Oberwolfach.Pent62
theorem hclosed : ∀ i:I, ∀ x:V, S i x → S i (next i x) := by intro i; fin_cases i <;> decide +kernel
theorem hvalid : ∀ i:I, ∀ x:V, S i x → E x (next i x) := by intro i; fin_cases i <;> decide +kernel
theorem hperiod : ∀ i:I, ∀ x:V, S i x → (next i)^[5] x=x := by intro i; fin_cases i <;> decide +kernel
theorem hinv : ∀ i:I, ∀ x:V, S i x → lookup x (next i x)=i := by intro i; fin_cases i <;> decide +kernel
theorem hhit : ∀ x y:V, E x y → S (lookup x y) x ∧ next (lookup x y) x=y := by intro i; fin_cases i <;> decide +kernel
def design : Design V I 5 E S := certDesign next lookup hclosed hvalid hperiod
  (fun i x hx=>least_five (hperiod i x hx) (by intro h; have H:=hvalid i x hx; rw [h] at H; exact H.1 rfl))
  hinv hhit
end Oberwolfach.Pent62
