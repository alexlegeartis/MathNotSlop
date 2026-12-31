import Push
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.Fin.Tuple.Basic
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset MeasureTheory
namespace Junk
noncomputable section

/-- At a positive finite horizon, the environment consists of all nonnegative
    finite weights W_s(i)=1+omega(s,i). Time is indexed from 0 here. -/
abbrev Env (n : ℕ) := Fin n → ℤ → ℝ≥0
abbrev Increments (n : ℕ) := Fin n → ℤ

def pathMass {n : ℕ} (p : Law ℤ) (a : Increments n) : ℝ≥0∞ :=
  ∏ s : Fin n, ENNReal.ofReal (p (a s))

def pos {n : ℕ} (a : Increments n) (s : Fin n) : ℤ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j≤s), a j

theorem pos_first {n : ℕ} (a : Increments (n+1)) : pos a 0=a 0 := by
  have H : Finset.univ.filter (fun j : Fin (n+1) => j≤0)={0} := by
    ext j; simp
  rw [pos,H]; simp

def pathEnergy {n : ℕ} (W : Env n) (a : Increments n) : ℝ≥0∞ :=
  ∏ s : Fin n, (W s (pos a s):ℝ≥0∞)

def partition {n : ℕ} (p : Law ℤ) (W : Env n) : ℝ≥0∞ :=
  ∑' a : Increments n, pathMass p a * pathEnergy W a

theorem lawENN_total (p : Law ℤ) : ∑' i, ENNReal.ofReal (p i)=1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg p.nonneg p.summable,p.total,ENNReal.ofReal_one]

theorem pathMass_cons (n : ℕ) (p : Law ℤ) (x : ℤ) (a : Increments n) :
    pathMass p (Fin.cons x a)=ENNReal.ofReal (p x)*pathMass p a := by
  simp [pathMass,Fin.prod_univ_succ]

theorem pathMass_total (p : Law ℤ) (n : ℕ) : ∑' a : Increments n,pathMass p a=1 := by
  induction n with
  | zero =>
    simp [pathMass]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ℤ)).tsum_eq (pathMass p),ENNReal.tsum_prod']
    change (∑' x : ℤ, ∑' a : Increments n, pathMass p (Fin.cons x a))=1
    simp_rw [pathMass_cons,ENNReal.tsum_mul_left,ih,mul_one]
    exact lawENN_total p

def envShift {n : ℕ} (h : Increments n) (W : Env n) : Env n :=
  fun s i => W s (i+h s)

theorem shift_measurable {n : ℕ} (h : Increments n) : Measurable (envShift h) := by
  apply measurable_pi_lambda
  intro s
  apply measurable_pi_lambda
  intro i
  exact (measurable_pi_apply (i+h s)).comp (measurable_pi_apply s)

theorem pathEnergy_measurable {n : ℕ} (a : Increments n) :
    Measurable (fun W : Env n => pathEnergy W a) := by
  unfold pathEnergy
  apply Finset.measurable_prod
  intro s _
  exact measurable_coe_nnreal_ennreal.comp ((measurable_pi_apply (pos a s)).comp (measurable_pi_apply s))

theorem partition_measurable {n : ℕ} (p : Law ℤ) :
    Measurable (fun W : Env n => partition p W) := by
  unfold partition
  apply Measurable.ennreal_tsum
  intro a
  exact measurable_const.mul (pathEnergy_measurable a)

/-- Exact (A1) and (A2) on the first n rows. All later rows may be extended by one. -/
def Admissible {n : ℕ} (μ : Measure (Env n)) : Prop :=
  (∀ h : Increments n, μ.map (envShift h)=μ) ∧
  (∫⁻ W, (∏ s : Fin n, (W s 0:ℝ≥0∞)) ∂μ)<⊤

/-- Stop-loss tests for the reversed convex order (the source's concave order).
    Equal and finite means hold under (A1),(A2), as checked below. -/
def loss {n : ℕ} (p : Law ℤ) (B : ℝ) (W : Env n) : ℝ≥0∞ :=
  ENNReal.ofReal (sl B (partition p W).toReal)

theorem loss_measurable {n : ℕ} (p : Law ℤ) (B : ℝ) :
    Measurable (loss (n:=n) p B) := by
  unfold loss sl
  exact ((partition_measurable p).ennreal_toReal.sub_const B |>.max measurable_const).ennreal_ofReal

def Universal (n : ℕ) (p q : Law ℤ) : Prop :=
  ∀ (μ : Measure (Env n)), IsProbabilityMeasure μ → Admissible μ → ∀ B : ℝ,
    (∫⁻ W, loss p B W ∂μ) ≤ ∫⁻ W, loss q B W ∂μ

theorem zeroEnergy_measurable (n : ℕ) :
    Measurable (fun W : Env n => ∏ s : Fin n, (W s 0:ℝ≥0∞)) := by
  apply Finset.measurable_prod
  intro s _
  exact measurable_coe_nnreal_ennreal.comp ((measurable_pi_apply 0).comp (measurable_pi_apply s))

theorem energy_mean {n : ℕ} (μ : Measure (Env n)) (h : Admissible μ) (a : Increments n) :
    (∫⁻ W, pathEnergy W a ∂μ) = ∫⁻ W, (∏ s : Fin n,(W s 0:ℝ≥0∞)) ∂μ := by
  calc
    _ = ∫⁻ W, (∏ s : Fin n, (envShift (pos a) W s 0:ℝ≥0∞)) ∂μ := by
      congr 1; funext W; simp [pathEnergy,envShift]
    _ = ∫⁻ W, (∏ s : Fin n, (W s 0:ℝ≥0∞)) ∂μ.map (envShift (pos a)) :=
      (lintegral_map (zeroEnergy_measurable n) (shift_measurable (pos a))).symm
    _ = _ := by rw [h.1]

theorem partition_mean {n : ℕ} (μ : Measure (Env n)) (h : Admissible μ) (p : Law ℤ) :
    (∫⁻ W, partition p W ∂μ)=∫⁻ W, (∏ s : Fin n,(W s 0:ℝ≥0∞)) ∂μ := by
  unfold partition
  rw [lintegral_tsum (f:=fun a W => pathMass p a * pathEnergy W a) (fun a => (measurable_const.mul (pathEnergy_measurable a)).aemeasurable)]
  have he (a : Increments n) : (∫⁻ W,pathMass p a*pathEnergy W a ∂μ)=
      pathMass p a*(∫⁻ W, (∏ s : Fin n,(W s 0:ℝ≥0∞)) ∂μ) := by
    rw [lintegral_const_mul _ (pathEnergy_measurable a),energy_mean μ h a]
  simp_rw [he,ENNReal.tsum_mul_right,pathMass_total,one_mul]

theorem partition_finite_mean {n : ℕ} (μ : Measure (Env n)) (h : Admissible μ) (p : Law ℤ) :
    (∫⁻ W,partition p W ∂μ)<⊤ := by rw [partition_mean μ h]; exact h.2

/-- A first row followed by deterministic ones is an exact one-step test
    at EVERY positive horizon, not just at t=1. -/
def firstOnly (n : ℕ) (v : ℤ→ℝ≥0) : Env (n+1) :=
  Fin.cons v (fun _ _ => 1)

theorem firstOnly_energy (n : ℕ) (v : ℤ→ℝ≥0) (a : Increments (n+1)) :
    pathEnergy (firstOnly n v) a=(v (a 0):ℝ≥0∞) := by
  simp [pathEnergy,firstOnly,Fin.prod_univ_succ,pos_first]

theorem partition_firstOnly (n : ℕ) (p : Law ℤ) (v : ℤ→ℝ≥0) :
    partition p (firstOnly n v)=∑' i : ℤ, ENNReal.ofReal (p i)*(v i:ℝ≥0∞) := by
  unfold partition
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ℤ)).tsum_eq _, ENNReal.tsum_prod']
  change (∑' x : ℤ, ∑' a : Increments n, pathMass p (Fin.cons x a) * pathEnergy (firstOnly n v) (Fin.cons x a))=_
  apply tsum_congr
  intro x
  simp only [pathMass_cons,firstOnly_energy,Fin.cons_zero]
  calc
    _ = ∑' a : Increments n, (ENNReal.ofReal (p x)*(v x:ℝ≥0∞))*pathMass p a := tsum_congr (fun a => by ac_rfl)
    _ = _ := by rw [ENNReal.tsum_mul_left,pathMass_total,mul_one]

end
end Junk

