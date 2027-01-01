import Simplex
import Variance
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
open Finset Set Filter MeasureTheory
noncomputable section
namespace StochSep
namespace Simplex
variable {Ω : Type*} [MeasurableSpace Ω]

theorem D_closed (d : ℕ) : IsClosed (D d) := by
  have E : D d = (⋂ i : Fin d, {x : Fin d→ℝ | 0≤x i}) ∩ {x : Fin d→ℝ | ∑ i,x i≤1} := by
    ext x; simp [D]
  rw [E]
  apply IsClosed.inter
  · exact isClosed_iInter (fun i=>isClosed_le continuous_const (continuous_apply i))
  · exact isClosed_le (continuous_finset_sum _ (fun i _=>continuous_apply i)) continuous_const

theorem D_compact (d : ℕ) : IsCompact (D d) := by
  have H : D d⊆Icc (0:Fin d→ℝ) (1:Fin d→ℝ) := by
    intro x hx
    refine ⟨hx.1,fun i=>?_⟩
    exact (single_le_sum (f:=x) (fun j _=>hx.1 j) (mem_univ i)).trans hx.2
  exact isCompact_Icc.of_isClosed_subset (D_closed d) H

def detX (d : ℕ) (x : Fin d→ℝ) (_ : Ω) := X x
def detY (d : ℕ) (x : Fin d→ℝ) (_ : Ω) := Y x

theorem det_process_X (d : ℕ) : Process (D d) (detX (Ω:=Ω) d) := fun _ _=>measurable_const
theorem det_process_Y (d : ℕ) : Process (D d) (detY (Ω:=Ω) d) := fun _ _=>measurable_const

theorem det_tuple (μ : Measure Ω) (d : ℕ) : TupleTest μ (D d) d (detX d) (detY d) := by
  intro n hn t a ht ha hs
  exact Eventually.of_forall (fun _=>finite_test hn t a ht ha hs)

theorem det_fails (μ : Measure Ω) [IsProbabilityMeasure μ] (d : ℕ) :
    ¬TupleTest μ (D d) (d+1) (detX d) (detY d) := by
  intro H
  have h := H (d+1) le_rfl vertex coeff vertex_mem (fun i=>(coeff_pos i).le) (coeff_sum d)
  have he : ∀ᵐ w ∂μ,X (middle d)≤0 := by
    simpa [detX,detY,middle,Y_vertex_mix_zero] using h
  obtain ⟨w,hw⟩ := he.exists
  exact (not_le_of_gt (X_middle_pos d)) hw

theorem det_no_separator (μ : Measure Ω) [IsProbabilityMeasure μ] (d : ℕ) :
    ¬∃ Z, Process (D d) Z ∧ ConvexProc μ (D d) Z ∧ Sandwich μ (D d) (detX d) (detY d) Z := by
  rintro ⟨Z,hZm,hC,hS⟩
  have htest : Test μ (D d) (d+1) (detX d) (detY d) := necessary_test (D_convex d) hC hS
  exact det_fails μ d ((tupleTest_iff_test ..).mpr htest)

theorem sharp_conclusion (μ : Measure Ω) [IsProbabilityMeasure μ] (d : ℕ) (hd : 1≤d) :
    IsCompact (D d) ∧ Convex ℝ (D d) ∧ Module.finrank ℝ (Fin d→ℝ)=d ∧
    Process (D d) (detX (Ω:=Ω) d) ∧ Process (D d) (detY (Ω:=Ω) d) ∧
    TupleTest μ (D d) d (detX d) (detY d) ∧
    ¬(∃ Z, Process (D d) Z ∧ ConvexProc μ (D d) Z ∧ Sandwich μ (D d) (detX d) (detY d) Z) :=
  ⟨D_compact d,D_convex d,Module.finrank_fin_fun ℝ,det_process_X d,det_process_Y d,
    det_tuple μ d,det_no_separator μ d⟩

theorem strong_sharp (μ : Measure Ω) [IsProbabilityMeasure μ] (d : ℕ) {C : Ω→ℝ} (hC : Measurable C) :
    Process (D d) (addQuad euclQ C (detX d)) ∧ Process (D d) (addQuad euclQ C (detY d)) ∧
    StrongTuple μ (D d) d euclQ C (addQuad euclQ C (detX d)) (addQuad euclQ C (detY d)) ∧
    ¬(∃ Z, Process (D d) Z ∧ StrongQ μ (D d) euclQ C Z ∧
      Sandwich μ (D d) (addQuad euclQ C (detX d)) (addQuad euclQ C (detY d)) Z) := by
  refine ⟨process_addQuad (det_process_X d) euclQ hC,process_addQuad (det_process_Y d) euclQ hC,?_,?_⟩
  · rw [strongTuple_iff,shift_addQuad,shift_addQuad]
    exact det_tuple μ d
  · rintro ⟨Z,hZm,hC',hS⟩
    apply det_no_separator μ d
    refine ⟨shift euclQ C Z,process_shift hZm euclQ hC,(strongQ_iff ..).mp hC',?_⟩
    have H := (sandwich_shift μ (D d) euclQ C _ _ Z).mp hS
    rwa [shift_addQuad,shift_addQuad] at H

def Qpoly (d : ℕ) : MvPolynomial (Fin d) ℝ := ∑ i,(MvPolynomial.X i)^2
theorem Qpoly_eval {d : ℕ} (x : Fin d→ℝ) : MvPolynomial.eval x (Qpoly d)=euclQ x := by
  simp [Qpoly,euclQ,map_sum]
theorem shifted_Xpoly_eval {d : ℕ} (x : Fin d→ℝ) (c : ℝ) :
    MvPolynomial.eval x (Xpoly d+MvPolynomial.C c*Qpoly d)=X x+c*euclQ x := by
  simp [eval_Xpoly,Qpoly_eval,map_add,map_mul]
theorem shifted_Ypoly_eval {d : ℕ} (x : Fin d→ℝ) (c : ℝ) :
    MvPolynomial.eval x (Ypoly d+MvPolynomial.C c*Qpoly d)=Y x+c*euclQ x := by
  simp [eval_Ypoly,Qpoly_eval,map_add,map_mul]

end Simplex
end StochSep
