import BarrierResidueMeanActual
import BarrierWindowUpperFinite
open scoped BigOperators
namespace OSP.Erdos413

theorem upper_residue_mean (ε L : ℝ) (p : ℕ) (h : numberLabels ε L<p) :
    (∑ j ∈ Finset.range p, (1-(residueLabel (numberLabels ε L) j).elim 1
      (fun i => (((i.val+1:ℕ):ℝ)/(ε*L))))) / (p:ℝ) =
    laplaceSum ε L / p := by
  have HE : (∑ j ∈ Finset.range p, (1-(residueLabel (numberLabels ε L) j).elim 1
      (fun i => (((i.val+1:ℕ):ℝ)/(ε*L))))) = laplaceSum ε L := by
    calc
      _ = ∑ j ∈ Finset.range p, hitWeight ε L j :=
        Finset.sum_congr rfl fun j _ => (hit_weight_matches_label ε L j).symm
      _ = _ := hit_weight_total ε L p h
  exact congrArg (fun y : ℝ => y / (p:ℝ)) HE

theorem upper_mean_total (P : Finset ℕ) (ε L : ℝ)
    (h : ∀ p∈P, numberLabels ε L<p) :
    (∑ p ∈ P, (∑ j ∈ Finset.range p, (1-(residueLabel (numberLabels ε L) j).elim 1
      (fun i => (((i.val+1:ℕ):ℝ)/(ε*L))))) / (p:ℝ)) =
    laplaceSum ε L * (∑ p ∈ P, (1:ℝ)/p) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [upper_residue_mean ε L p (h p hp)]
  ring

theorem upper_residue_absolute_sum (ε L : ℝ) (p : ℕ) (h : numberLabels ε L<p)
    (he : 0<ε) (hL : 0<L) :
    (∑ j ∈ Finset.range p, |1-(residueLabel (numberLabels ε L) j).elim 1
      (fun i => (((i.val+1:ℕ):ℝ)/(ε*L)))|) = laplaceSum ε L := by
  simp_rw [← hit_weight_matches_label, abs_of_nonneg (hit_weight_bounds he hL _).1]
  exact hit_weight_total ε L p h

#print axioms upper_mean_total
#print axioms upper_residue_absolute_sum
end OSP.Erdos413
