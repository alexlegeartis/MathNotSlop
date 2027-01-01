import Result
import LineNull

open Filter Set Topology MeasureTheory
noncomputable section
namespace Stevic

theorem full_increment_result {r : ℝ} {x : ℕ→ℝ} (h : Sol r x) (hr : 0<r) (hr1 : r<1) :
    (∃ N : ℕ, ∀ n≥N, x n<x (n+1)) ∧ Tendsto x atTop atTop ∧
    ∃ C : ℝ, Big 2 2 (fun n=>x n-G r C n) := by
  obtain ⟨N,hN⟩ := eventually_inc h hr.le
  refine ⟨⟨N,fun n hn=>?_⟩,?_,expansion h hr hr1⟩
  · have H := hN n hn
    linarith
  · exact tendsto_atTop_mono' atTop (lower_linear h hr.le) (by
      have H := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
      exact H.atTop_mul_const (by norm_num : (0:ℝ)<1/2) |>.congr (fun n=>by ring))

theorem shifted_L (r C : ℝ) (m : ℕ) : L r (C+A r*m)=L r C+B r*m := by
  unfold L E B
  ring

theorem original_indexing {r : ℝ} {x : ℕ→ℝ} (h : Sol r x) (hr : 0<r) (hr1 : r<1) :
    ∃ C : ℝ, Big 2 2 (fun n=>x (n+1)-G r C n) := by
  obtain ⟨C,hC⟩ := expansion h hr hr1
  refine ⟨C+A r,?_⟩
  have H := shift_model5 hC 1
  apply Big.congr H
  exact Eventually.of_forall (fun n=>by
    simp only [Nat.cast_one,mul_one,G]
    rw [show L r (C+A r)=L r C+B r by simpa using shifted_L r C 1])

namespace Putnam

theorem full_generic_nontrivial {k : ℕ} (A : ℝ) (hA : 0≤A) (b : Bool)
    {p q r s : Fin (k+2)} (hpq : p<q) (hrs : r<s) (hord : r.val+s.val<p.val+q.val) :
    ∃ G : Set (Fin (k+2)→ℝ), Dense G ∧ IsGδ G ∧ volume Gᶜ=0 ∧
      (∀ u∈G, (∀ i,0<u i) → ∃ x, sourceSol A b p q r s u x) ∧
      (∃ u∈G, ∀ i,0<u i) :=
  generic_nontrivial poly_null A hA b hpq hrs hord

theorem positive_relative {σ : Type} [Fintype σ] {G : Set (σ→ℝ)}
    (hD : Dense G) (hG : IsGδ G) (hM : volume Gᶜ=0) :
    Dense ((Subtype.val : positiveOrthant σ→(σ→ℝ)) ⁻¹' G) ∧
    IsGδ ((Subtype.val : positiveOrthant σ→(σ→ℝ)) ⁻¹' G) ∧
    (volume.restrict (positiveOrthant σ)) Gᶜ=0 := by
  refine ⟨hD.preimage orthant_open.isOpenMap_subtype_val,
    hG.preimage continuous_subtype_val,?_⟩
  exact le_antisymm ((Measure.restrict_le_self : volume.restrict (positiveOrthant σ) ≤ volume) Gᶜ |>.trans_eq hM) bot_le

end Putnam
end Stevic

#print axioms Stevic.full_increment_result
#print axioms Stevic.original_indexing
#print axioms Stevic.half_expansion
#print axioms Stevic.positive_shift
#print axioms Stevic.problem7_exist
#print axioms Stevic.shifted_L
#print axioms Stevic.initSol_correct
#print axioms Stevic.Putnam.poly_null
#print axioms Stevic.Putnam.witness
#print axioms Stevic.Putnam.rawFin_source
#print axioms Stevic.Putnam.states_ne_one_all
#print axioms Stevic.Putnam.full_generic_nontrivial

#print axioms Stevic.Putnam.positive_relative
