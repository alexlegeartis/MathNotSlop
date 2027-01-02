import Source
import Threshold
import LowerBound
import Virial
import Compare
open Real Set
namespace Tk
noncomputable section
def oddN (k : ℕ) := 2*k+3
lemma odd_root (J : JacobiInput) (T : TkachevInput) {k : ℕ} (hk : 1≤k) :
    FirstRoot k 1 ((rho (oddN k))^2) := by
  simpa only [oddN,show 2*(k+1)+1=2*k+3 by omega] using root_data J T hk (by decide : 1≤1)
def oddSol (J : JacobiInput) (T : TkachevInput) (k : ℕ) (hk : 1≤k) :
    Sol (aN (oddN k)) (oddC k (aN (oddN k))) (beta (oddN k)) :=
  solPoly k _ _ (aN_pos (by unfold oddN; omega)) (beta_pos T (by unfold oddN; omega))
    (by rw [beta_sq _ (by unfold oddN; omega)]; exact odd_root J T hk)
lemma oddC_eq (k : ℕ) : oddC k (aN (oddN k))=TkScalar.H (angle (oddN k))-aN (oddN k) := by
  unfold angle
  rw [TkScalar.rescale_H (show 0<(oddN k:ℝ) by unfold oddN; positivity)]
  unfold oddC aN angle oddN
  push_cast
  ring
lemma angle_small {k : ℕ} (hk : 9≤k) : angle (oddN k)≤π/20 := by
  unfold angle
  apply div_le_div_of_nonneg_left pi_pos.le (by norm_num)
  exact_mod_cast (show 20≤oddN k by unfold oddN; omega)
lemma angle_odd_lt (k : ℕ) : angle (oddN (k+1))<angle (oddN k) := by
  unfold angle
  exact div_lt_div_of_pos_left pi_pos (by unfold oddN; positivity)
    (by exact_mod_cast (show oddN k<oddN (k+1) by unfold oddN; omega))
theorem tail_odd (J : JacobiInput) (T : TkachevInput) {k : ℕ} (hk : 9≤k) :
    beta (oddN k)<beta (oddN (k+1)) := by
  let A:=oddSol J T k (by omega)
  let B:=oddSol J T (k+1) (by omega)
  have th := TkScalar.threshold (angle_pos (show 2≤oddN (k+1) by unfold oddN; omega))
    (angle_odd_lt k) (angle_small hk)
  have th' :
      aN (oddN (k+1))<aN (oddN k) ∧
      oddC k (aN (oddN k))<oddC (k+1) (aN (oddN (k+1))) ∧
      0<aN (oddN k)*oddC (k+1) (aN (oddN (k+1)))-aN (oddN (k+1))*oddC k (aN (oddN k)) ∧
      (oddC (k+1) (aN (oddN (k+1)))-oddC k (aN (oddN k)))/
      (aN (oddN k)*oddC (k+1) (aN (oddN (k+1)))-aN (oddN (k+1))*oddC k (aN (oddN k)))<49/108 := by
    rw [oddC_eq k,oddC_eq (k+1)]
    exact th
  obtain ⟨hab,hcd,hcoef,hcut⟩ := th'
  obtain ⟨_,ha,_,hH⟩ := TkScalar.bounds (angle_pos (show 2≤oddN (k+1) by unfold oddN; omega))
    (angle_small (show 9≤k+1 by omega))
  have hc : oddC (k+1) (aN (oddN (k+1)))<10 := by
    rw [oddC_eq]; exact (sub_lt_self _ (aN_pos (by unfold oddN; omega))).trans hH
  have lower := first_lower B ha hc
  exact compare_roots A B hab hcd hcoef hcut lower (moment B) (weight_mass_pos B)
end
end Tk
