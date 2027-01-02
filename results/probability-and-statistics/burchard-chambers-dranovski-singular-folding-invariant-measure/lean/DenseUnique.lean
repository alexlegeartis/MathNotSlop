import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.DenseEmbedding
import Mathlib.Tactic
open Set Function MeasureTheory Topology
namespace FoldDK
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [CompactSpace X] [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [HasOuterApproxClosed X]
  {a : X}
lemma all_translates (dense : DenseRange (fun j : ℤ => j • a))
    (μ : Measure X) [IsFiniteMeasure μ] (h : μ.map (fun y => a+y) = μ)
    (f : X → ℝ) (cf : Continuous f) (x : X) :
    (∫ y, f (x+y) ∂μ) = ∫ y, f y ∂μ := by
  let I := fun z : X => ∫ y, f (z+y) ∂μ
  have cI : Continuous I := by
    simpa [I] using (continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun z y : X => f (z+y)) (cf.comp (continuous_fst.add continuous_snd)) isCompact_univ)
  have step (z : X) : I (z+a) = I z := by
    have hm : Continuous (fun y : X => a+y) := continuous_const.add continuous_id
    have hz : Continuous (fun y : X => f (z+y)) := cf.comp (continuous_const.add continuous_id)
    have eq := integral_map (μ := μ) hm.measurable.aemeasurable hz.aestronglyMeasurable
    rw [h] at eq
    simpa only [I,add_assoc] using eq.symm
  have hc : I = fun _ => I 0 := by
    apply dense.equalizer cI continuous_const
    funext j
    change I (j • a) = I 0
    induction j using Int.induction_on with
    | zero => simp
    | succ n ih => rw [add_smul,one_smul,step,ih]
    | pred n ih =>
      rw [sub_smul,one_smul,← step (_ - a),sub_add_cancel,ih]
  have hh := congrFun hc x
  simpa [I] using hh
lemma dense_unique (dense : DenseRange (fun j : ℤ => j • a))
    (μ ν : Measure X) (hm : IsFiniteMeasure μ) (hn : IsFiniteMeasure ν)
    (hu : μ.map (fun x => a+x) = μ) (hv : ν.map (fun x => a+x) = ν)
    (mass : μ.real univ = ν.real univ) : μ = ν := by
  by_cases h0 : ν.real univ = 0
  · have m0 := (measureReal_eq_zero_iff (measure_ne_top μ univ)).mp (mass.trans h0)
    have n0 := (measureReal_eq_zero_iff (measure_ne_top ν univ)).mp h0
    exact (Measure.measure_univ_eq_zero.mp m0).trans (Measure.measure_univ_eq_zero.mp n0).symm
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have h := integral_integral_swap_of_hasCompactSupport (μ := ν) (ν := μ)
    (f := fun x y : X => f (x+y)) (f.continuous.comp (continuous_fst.add continuous_snd))
    (HasCompactSupport.of_compactSpace _)
  have rhs (y : X) : (∫ x, f (x+y) ∂ν) = ∫ x, f x ∂ν := by
    simpa only [add_comm y] using all_translates dense ν hv f f.continuous y
  simp only [all_translates dense μ hu f f.continuous,rhs,integral_const,smul_eq_mul,mass] at h
  exact mul_left_cancel₀ h0 h
end FoldDK
