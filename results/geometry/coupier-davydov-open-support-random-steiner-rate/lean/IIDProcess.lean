import DriftGeometry
import Mathlib.MeasureTheory.Constructions.Pi
open Set Metric MeasureTheory Filter
open scoped ENNReal symmDiff RealInnerProductSpace NNReal Topology
namespace Steiner
noncomputable section

/-- Finite initial segments have the actual product law.
This is the usual definition of independent identically distributed directions. -/
def observations {d : ℕ} {Ω : Type*} (U : ℕ → Ω → Sphere d) (n : ℕ) (ω : Ω) : Fin n → Sphere d :=
  fun i=>U i ω
def IID {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ν : Measure (Sphere d)) (U : ℕ → Ω → Sphere d) : Prop :=
  (∀ n, Measurable (U n)) ∧ ∀ n : ℕ, μ.map (observations U n) = Measure.pi (fun _ : Fin n => ν)
lemma prefix_meas {d} {Ω : Type*} [MeasurableSpace Ω] {U : ℕ→Ω→Sphere d}
    (hU : ∀ n, Measurable (U n)) (n : ℕ) : Measurable (observations U n) :=
  measurable_pi_lambda _ (fun i=>hU i)

def evalPrefix {d : ℕ} {R : ℝ} {hd : 0<d} (S : SteinerOp hd R) (K0 : State d R) :
    (n : ℕ) → (Fin n → Sphere d) → State d R
  | 0, _ => K0
  | n+1, p => S.map (p (Fin.last n),evalPrefix S K0 n (fun i=>p i.castSucc))

lemma evalPrefix_meas {d} {R} {hd : 0<d} (S : SteinerOp hd R) (K0 : State d R) (n : ℕ) :
    Measurable (evalPrefix S K0 n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact S.continuous.measurable.comp ((measurable_pi_apply (Fin.last n)).prodMk
      (ih.comp (measurable_pi_lambda _ (fun i=>measurable_pi_apply i.castSucc))))

def traj {d : ℕ} {R : ℝ} {hd : 0<d} (S : SteinerOp hd R) (K0 : State d R)
    {Ω : Type*} (U : ℕ → Ω → Sphere d) (n : ℕ) (ω : Ω) : State d R :=
  evalPrefix S K0 n (observations U n ω)
lemma traj_zero {d : ℕ} {R : ℝ} {hd : 0<d} (S : SteinerOp hd R) (K0 : State d R)
    {Ω : Type*} (U : ℕ → Ω → Sphere d) (ω : Ω) : traj S K0 U 0 ω=K0 := rfl
lemma traj_succ {d : ℕ} {R : ℝ} {hd : 0<d} (S : SteinerOp hd R) (K0 : State d R)
    {Ω : Type*} (U : ℕ → Ω → Sphere d) (n : ℕ) (ω : Ω) :
    traj S K0 U (n+1) ω = S.map (U n ω,traj S K0 U n ω) := rfl
lemma traj_meas {d : ℕ} {R : ℝ} {hd : 0<d} (S : SteinerOp hd R) (K0 : State d R)
    {Ω : Type*} [MeasurableSpace Ω] {U : ℕ → Ω → Sphere d} (hU : ∀ n,Measurable (U n)) (n : ℕ) :
    Measurable (traj S K0 U n) :=
  (evalPrefix_meas S K0 n).comp (prefix_meas hU n)

def energy {d : ℕ} {R : ℝ} {hd : 0<d} (S : SteinerOp hd R) (K0 : State d R)
    {Ω : Type*} (U : ℕ → Ω → Sphere d) (n : ℕ) (ω : Ω) : ℝ :=
  deficit (traj S K0 U n ω).val
lemma energy_nonneg {d : ℕ} {R : ℝ} {hd : 0<d} (S : SteinerOp hd R) (K0 : State d R)
    {Ω : Type*} (U : ℕ → Ω → Sphere d) (n : ℕ) (ω : Ω) :
    0≤energy S K0 U n ω := deficit_nonneg (traj S K0 U n ω).property
lemma energy_antitone {d : ℕ} {R : ℝ} (hR : 1≤R) {hd : 0<d} (S : SteinerOp hd R) (K0 : State d R)
    {Ω : Type*} (U : ℕ → Ω → Sphere d) (ω : Ω) : Antitone (fun n=>energy S K0 U n ω) := by
  apply antitone_nat_of_succ_le
  intro n
  exact sub_nonneg.mp (loss_nonneg hR S (U n ω) (traj S K0 U n ω))
lemma energy_meas {d : ℕ} {R : ℝ} {hd : 0<d} (S : SteinerOp hd R) (K0 : State d R)
    (mPrior : CDVolumeLipschitz d) (hR : 1≤R)
    {Ω : Type*} [MeasurableSpace Ω] {U : ℕ → Ω → Sphere d} (hU : ∀ n,Measurable (U n)) (n : ℕ) :
    Measurable (energy S K0 U n) :=
  (deficit_continuous mPrior hR).measurable.comp (traj_meas S K0 hU n)
lemma energy_integrable {d : ℕ} {R : ℝ} {hd : 0<d} (S : SteinerOp hd R) (K0 : State d R)
    (mPrior : CDVolumeLipschitz d) (hR : 1≤R)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U : ℕ → Ω → Sphere d} (hU : ∀ n,Measurable (U n)) (n : ℕ) :
    Integrable (energy S K0 U n) μ := by
  refine (integrable_const (R^2*κ d)).mono (energy_meas S K0 mPrior hR hU n).aestronglyMeasurable
    (Eventually.of_forall fun ω=>?_)
  rw [Real.norm_of_nonneg (energy_nonneg S K0 U n ω),
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg R) (κ_pos d).le)]
  exact deficit_bounded hR (traj S K0 U n ω).property

lemma split_prefix_map {d} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : Measure (Sphere d)} [IsProbabilityMeasure ν] {U : ℕ→Ω→Sphere d}
    (hU : IID μ ν U) (n : ℕ) :
    μ.map (fun ω=>(U n ω,observations U n ω)) = ν.prod (Measure.pi (fun _ : Fin n => ν)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=> Sphere d) (Fin.last n)
  have he : (fun ω=>(U n ω,observations U n ω)) = e ∘ observations U (n+1) := by
    funext ω
    apply Prod.ext
    · rfl
    · funext i
      change U i ω = U ((Fin.last n).succAbove i) ω
      rw [Fin.succAbove_last_apply]
      rfl
  rw [he,← Measure.map_map e.measurable (prefix_meas hU.1 (n+1)),hU.2]
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) (Fin.last n)).map_eq

end
end Steiner
