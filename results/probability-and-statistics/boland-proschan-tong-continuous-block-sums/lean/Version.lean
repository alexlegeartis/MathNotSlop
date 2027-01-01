import Domain
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.LinearAlgebra.Matrix.Notation

open MeasureTheory Set Filter Topology Matrix ENNReal
noncomputable section
namespace BlockSums

def TMat : Matrix (Fin 2) (Fin 2) ℝ := !![3/4,1/4;1/4,3/4]

theorem TMat_det : TMat.det = 1/2 := by
  rw [Matrix.det_fin_two]
  change (3/4:ℝ)*(3/4)-(1/4)*(1/4)=1/2
  norm_num

theorem T_eq : T = Matrix.toLin' TMat := by
  funext y
  ext i
  fin_cases i <;> simp [T,TMat,Matrix.toLin'_apply,dotProduct,Fin.sum_univ_two] <;> ring

theorem T_cont : Continuous T := by unfold T; fun_prop

theorem T_map : Measure.map T volume = (2:ℝ≥0∞) • volume := by
  rw [T_eq,Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [TMat_det]; norm_num),TMat_det]
  norm_num

theorem T_quasi : Measure.QuasiMeasurePreserving T volume volume :=
  ⟨T_cont.measurable,by rw [T_map]; exact Measure.smul_absolutelyContinuous⟩

/-- A strict local reversal cannot be repaired by changing any null set. -/
theorem no_version {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {U : X → X} {g h : X → ℝ} {x : X}
    (ht : Measure.QuasiMeasurePreserving U μ μ)
    (hc : ContinuousAt g x) (hd : ContinuousAt (g ∘ U) x)
    (gap : g (U x) < g x) (he : g =ᵐ[μ] h) (hf : ∀ y, h y ≤ h (U y)) : False := by
  have hn : {y | g (U y) < g y} ∈ 𝓝 x := hd.eventually_lt hc gap
  have hp := μ.measure_pos_of_mem_nhds hn
  have hz : μ {y | g (U y) < g y} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [he, ht.ae he] with y hy hy'
    rw [hy,hy']
    exact not_lt_of_ge (hf y)
  exact hp.ne' hz

theorem density_ae {n : ℕ} {u v : V n → ℝ}
    (hu : Measurable u) (hv : Measurable v) (hu0 : ∀ x,0≤u x) (hv0 : ∀ x,0≤v x)
    (he : density u=density v) : u=ᵐ[(volume : Measure (V n))]v := by
  have H := (withDensity_eq_iff_of_sigmaFinite
    (ENNReal.measurable_ofReal.comp hu).aemeasurable
    (ENNReal.measurable_ofReal.comp hv).aemeasurable).mp he
  filter_upwards [H] with x hx
  have H' := congrArg ENNReal.toReal hx
  simpa [ENNReal.toReal_ofReal (hu0 x),ENNReal.toReal_ofReal (hv0 x)] using H'

def HasSchurDensity {n : ℕ} (μ : Measure (V n)) : Prop :=
  ∃ h : V n→ℝ, Measurable h ∧ (∀ x,0≤h x) ∧ density h=μ ∧ SchurConcave h

/-- Even modifications taking arbitrary real values on their exceptional
null sets cannot repair Schur-concavity. -/
theorem strict_gap_no_ae_version {u h : V 2→ℝ}
    (hp : ContinuousAt u p) (hq : ContinuousAt u q) (hgap : u q<u p)
    (he : u=ᵐ[(volume : Measure (V 2))]h) : ¬ SchurConcave h := by
  intro hschur
  have hcomp : ContinuousAt (u ∘ T) p := by
    apply ContinuousAt.comp _ T_cont.continuousAt
    rwa [T_p]
  have hg : u (T p)<u p := by rwa [T_p]
  exact no_version T_quasi hp hcomp hg he
    (fun y=>hschur y (T y) (majorizes_T y))

theorem strict_gap_no_density {u : V 2→ℝ} (hu : Measurable u) (hu0 : ∀ x,0≤u x)
    (hp : ContinuousAt u p) (hq : ContinuousAt u q) (hgap : u q<u p) :
    ¬ HasSchurDensity (density u) := by
  rintro ⟨h,hh,hh0,he,hschur⟩
  exact strict_gap_no_ae_version hp hq hgap (density_ae hu hh hu0 hh0 he.symm) hschur

theorem g_no_ae_version {h : V 2→ℝ} (he : g=ᵐ[(volume : Measure (V 2))]h) :
    ¬ SchurConcave h :=
  strict_gap_no_ae_version g_cont_p g_cont_q gap he

theorem g_no_density_version : ¬ HasSchurDensity (density g) :=
  strict_gap_no_density g_meas g_nonneg g_cont_p g_cont_q gap

end BlockSums
