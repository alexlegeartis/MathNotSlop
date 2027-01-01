import Crossover
import Table
open Set Filter Topology MeasureTheory
namespace CS

/-- Full literal counterexample on the exact polygon, with finite-perimeter
    Borel witnesses also valid against all completed-measurable competitors. -/
theorem main_counterexample (priorJ : PolygonJordanInput) (priorP : PolygonPerimInput)
    (priorD : DiskInput) (priorI : IsoInput) (priorE : CSExistInput)
    (priorC : CSCompactInput) (priorL : LSExtremesInput) (priorU : LSUniquenessInput) :
    Ω=interior closedShape ∧ Jordan Ω ∧ volume (frontier Ω)=0 ∧ NoNeck Ω ∧
    (∃ p>1,∃ E F, MeasurableSet E ∧ MeasurableSet F ∧ Cheeger Ω p E ∧ Cheeger Ω p F ∧
      area E≤V0 ∧ V1≤area F ∧ area E<area F) := by
  obtain ⟨p,hp,E,F,hE,hF,hl,hr⟩ := crossover priorJ priorP priorD priorI priorE priorC priorL priorU
  obtain ⟨E',hE',hmE,he⟩ := Cheeger_borel_rep Ω_open.measurableSet hE
  obtain ⟨F',hF',hmF,hf⟩ := Cheeger_borel_rep Ω_open.measurableSet hF
  refine ⟨Ω_eq_int_shape,Ω_jordan priorJ,frontier_measure_zero,no_necks,p,hp,E',F',hmE,hmF,hE',hF',?_,?_,?_⟩
  · rw [he]; exact hl
  · rw [hf]; exact hr
  · rw [he,hf]; exact hl.trans_lt (V0_lt_V1.trans_le hr)

/-- Full explicit geometric inequalities underlying the proof, with no external
    theorem premises in addition to the mathematical kernel's standard axioms. -/
theorem main_geometry :
    Ω=interior closedShape ∧ NoNeck Ω ∧ volume (frontier Ω)=0 ∧
      1≤R Ω ∧ R Ω≤1+a^2/4 ∧ C a=Core∪Tendril ∧
      Core=coreSpec ∧ Core∩Tendril=({(0,0)}:Set Point) ∧ (∀ p,p∈C a ↔ ErosionTable p) ∧ area Ω=9 ∧ 21/4≤V0 ∧ Real.pi*(R Ω)^2<V0 ∧
      V0<V1 ∧ V1<area Ω :=
  ⟨Ω_eq_int_shape,no_necks,frontier_measure_zero,R_bounds.1,R_bounds.2,erosion_decomp,core_eq,core_tendril_attach,erosion_table,area_Ω,V0_lower,V0_above_inball,V0_lt_V1,V1_lt_M⟩

end CS
#print axioms CS.main_counterexample
#print axioms CS.main_geometry
#print axioms CS.Cheeger_borel_rep
#print axioms CS.MinF_borel_rep
#print axioms CS.no_intermediate
#print axioms CS.low_volume
