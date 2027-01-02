import Split
open MeasureTheory Set Filter
open scoped ENNReal
namespace ZR
noncomputable section
variable {X : Type*} [MeasurableSpace X] (O : MOrder X) (μ : Measure X) [IsProbabilityMeasure μ]
def below (y : X) := {x | O.rel x y}
def above (x : X) := {y | O.rel x y}
def between (z : X×X) := above O z.1 ∩ below O z.2
def p (y : X) := μ.real (below O y)
def q (x : X) := μ.real (above O x)
def h (z : X×X) := μ.real (between O z)
lemma below_meas (y : X) : MeasurableSet (below O y) :=
  (measurable_id.prodMk measurable_const) O.meas
lemma above_meas (x : X) : MeasurableSet (above O x) :=
  (measurable_const.prodMk measurable_id) O.meas
lemma between_meas (z : X×X) : MeasurableSet (between O z) := (above_meas O z.1).inter (below_meas O z.2)
lemma between_joint : MeasurableSet {z : (X×X)×X | z.2 ∈ between O z.1} := by
  change MeasurableSet ({z : (X×X)×X | O.rel z.1.1 z.2} ∩ {z | O.rel z.2 z.1.2})
  exact ((measurable_fst.fst.prodMk measurable_snd) O.meas).inter
    ((measurable_snd.prodMk measurable_fst.snd) O.meas)
lemma p_meas : Measurable (p O μ) := (measurable_measure_prodMk_right (μ:=μ) O.meas).ennreal_toReal
lemma q_meas : Measurable (q O μ) := (measurable_measure_prodMk_left (ν:=μ) O.meas).ennreal_toReal
lemma h_meas : Measurable (h O μ) := (measurable_measure_prodMk_left (ν:=μ) (between_joint O)).ennreal_toReal
lemma p_bounds (y : X) : 0≤p O μ y ∧ p O μ y≤1 := prob_bounds μ _
lemma q_bounds (x : X) : 0≤q O μ x ∧ q O μ x≤1 := prob_bounds μ _
lemma h_bounds (z : X×X) : 0≤h O μ z ∧ h O μ z≤1 := prob_bounds μ _
lemma h_lower (z : X×X) : p O μ z.2+q O μ z.1-1≤h O μ z := by
  have E := measureReal_union_add_inter (μ:=μ) (s:=above O z.1) (t:=below O z.2) (below_meas O z.2)
  have H := (prob_bounds μ (above O z.1 ∪ below O z.2)).2
  unfold p q h between
  linarith
lemma h_zero {z : X×X} (hz : ¬O.rel z.1 z.2) : h O μ z=0 := by
  have E : between O z=∅ := by
    ext w; simp only [between,above,below,mem_inter_iff,mem_setOf_eq,mem_empty_iff_false]
    exact ⟨fun H=>hz (O.trans H.1 H.2),False.elim⟩
  simp [h,E]
end
end ZR
