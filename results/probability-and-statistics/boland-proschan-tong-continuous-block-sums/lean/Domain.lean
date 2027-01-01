import Fiber
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp

open MeasureTheory Set Filter Topology
open scoped BigOperators
noncomputable section
namespace BlockSums

theorem mean_cont : Continuous mean := by
  unfold mean
  fun_prop

theorem c_cont : Continuous c := by unfold c; fun_prop
theorem a_cont : Continuous a := by unfold a; fun_prop
theorem area_cont : Continuous area := by unfold area; fun_prop

theorem lower_closed : IsClosed {x : V 4 | lower x} := by
  have H : {x : V 4 | lower x} = ⋂ i : Fin 4,{x : V 4 | -1≤x i-mean x} := by
    ext x; simp [lower]
  rw [H]
  exact isClosed_iInter fun i => isClosed_le continuous_const ((continuous_apply i).sub mean_cont)

theorem upper_closed : IsClosed {x : V 4 | upper x} := by
  have H : {x : V 4 | upper x} = ⋂ i : Fin 4,{x : V 4 | x i-mean x≤1} := by
    ext x; simp [upper]
  rw [H]
  exact isClosed_iInter fun i => isClosed_le ((continuous_apply i).sub mean_cont) continuous_const

theorem D_closed : IsClosed D := by
  exact (isClosed_le mean_cont.abs continuous_const).inter (lower_closed.union upper_closed)

theorem D_meas : MeasurableSet D := D_closed.measurableSet

theorem D_bounds {x : V 4} (h : x∈D) (i : Fin 4) : |x i|≤4 := by
  obtain ⟨hc,hl|hu⟩ := h
  · have h0:=hl 0; have h1:=hl 1; have h2:=hl 2; have h3:=hl 3
    have hc' := abs_le.mp hc
    unfold mean at h0 h1 h2 h3 hc'
    rw [Fin.sum_univ_four] at h0 h1 h2 h3 hc'
    fin_cases i
    · change |x 0|≤4; rw [abs_le]; constructor <;> linarith [hc'.1,hc'.2]
    · change |x 1|≤4; rw [abs_le]; constructor <;> linarith [hc'.1,hc'.2]
    · change |x 2|≤4; rw [abs_le]; constructor <;> linarith [hc'.1,hc'.2]
    · change |x 3|≤4; rw [abs_le]; constructor <;> linarith [hc'.1,hc'.2]
  · have h0:=hu 0; have h1:=hu 1; have h2:=hu 2; have h3:=hu 3
    have hc' := abs_le.mp hc
    unfold mean at h0 h1 h2 h3 hc'
    rw [Fin.sum_univ_four] at h0 h1 h2 h3 hc'
    fin_cases i
    · change |x 0|≤4; rw [abs_le]; constructor <;> linarith [hc'.1,hc'.2]
    · change |x 1|≤4; rw [abs_le]; constructor <;> linarith [hc'.1,hc'.2]
    · change |x 2|≤4; rw [abs_le]; constructor <;> linarith [hc'.1,hc'.2]
    · change |x 3|≤4; rw [abs_le]; constructor <;> linarith [hc'.1,hc'.2]

theorem D_compact : IsCompact D := by
  refine IsCompact.of_isClosed_subset
    (isCompact_Icc : IsCompact (Icc (fun _ : Fin 4 => (-4 : ℝ)) (fun _ => 4))) D_closed ?_
  intro x hx
  exact ⟨fun i=>(abs_le.mp (D_bounds hx i)).1,fun i=>(abs_le.mp (D_bounds hx i)).2⟩

theorem f_meas : Measurable f := by
  classical
  unfold f
  exact measurable_const.ite D_meas measurable_const

theorem g_meas : Measurable g := by
  classical
  unfold g
  exact ((area_cont.comp a_cont).div_const 128).measurable.ite
    ((isClosed_le c_cont.abs continuous_const).inter
      (isClosed_le a_cont.abs continuous_const)).measurableSet measurable_const

theorem g_bounded (y : V 2) : |g y|≤1 := by
  classical
  rw [abs_of_nonneg (g_nonneg y)]
  unfold g
  split
  next h =>
    unfold area
    nlinarith [h.2, sq_nonneg (a y)]
  next => norm_num

theorem g_cont_at {y : V 2} (hc : |c y|<1) (ha : |a y|<1) : ContinuousAt g y := by
  have H : ContinuousAt (fun z => area (a z)/128) y :=
    ((area_cont.comp a_cont).div_const 128).continuousAt
  apply H.congr
  filter_upwards [c_cont.abs.continuousAt.eventually (Iio_mem_nhds hc),
    a_cont.abs.continuousAt.eventually (Iio_mem_nhds ha)] with z hz hw
  simp [g,le_of_lt (show |c z|<1 from hz),le_of_lt (show |a z|<1 from hw)]

theorem g_cont_p : ContinuousAt g p := by
  apply g_cont_at <;> norm_num [p,c,a,abs_of_nonneg]
theorem g_cont_q : ContinuousAt g q := by
  apply g_cont_at <;> norm_num [q,c,a,abs_of_nonneg]

def density {n : ℕ} (h : V n → ℝ) : Measure (V n) :=
  volume.withDensity fun x=>ENNReal.ofReal (h x)

def IsDensity {n : ℕ} (h : V n → ℝ) : Prop :=
  Measurable h ∧ (∀ x,0≤h x) ∧ density h univ=1

theorem density_f : density f = ENNReal.ofReal (1/128:ℝ) • (volume.restrict D) := by
  classical
  have he : (fun x=>ENNReal.ofReal (f x)) =
      D.indicator (fun _=>ENNReal.ofReal (1/128:ℝ)) := by
    ext x
    by_cases h : x∈D <;> simp [f,h]
  rw [density,he,withDensity_indicator D_meas,withDensity_const]

end BlockSums
