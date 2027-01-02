import Tail
import FiniteOrder
import EvenFinal
namespace Tk
/-- Every odd step, including the first 3→5 and all tail steps. -/
theorem odd_step (J : JacobiInput) (T : TkachevInput) (k : ℕ) :
    beta (oddN k)<beta (oddN (k+1)) := by
  by_cases h : k=0
  · subst k; exact first_odd J T
  by_cases h' : k≤8
  · exact finite_odd J T (show 1≤k by omega) h'
  · exact tail_odd J T (show 9≤k by omega)
/-- Tkachev's original remaining odd-order question, for the actual disk critical overlap. -/
theorem odd_monotone (J : JacobiInput) (T : TkachevInput) (m : ℕ) (hm : 2≤m) :
    beta (2*m-1)<beta (2*m+1) := by
  have H := odd_step J T (m-2)
  simpa only [oddN,show 2*(m-2)+3=2*m-1 by omega,
    show 2*((m-2)+1)+3=2*m+1 by omega] using H
/-- Both of the original subsequences, with the even comparison explicitly prior-dependent. -/
theorem both_parities (J : JacobiInput) (T : TkachevInput) (E : EvenScaleInput)
    (m : ℕ) (hm : 2≤m) :
    beta (2*m-1)<beta (2*m+1) ∧ beta (2*m)<beta (2*m+2) :=
  ⟨odd_monotone J T m hm,even_final J T E m hm⟩
end Tk
