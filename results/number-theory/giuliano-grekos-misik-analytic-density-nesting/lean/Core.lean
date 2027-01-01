import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic

open Filter Set Finset Real
open scoped Topology
namespace Density

noncomputable section

def posZero : Filter ℝ := 𝓝[>] (0:ℝ)
instance : NeBot posZero := by unfold posZero; infer_instance

def UnitSeq (a : ℕ→ℝ) : Prop := ∀ n, 0≤a n ∧ a n≤1

structure Clock where
  H : ℕ→ℝ
  nonneg : ∀ n, 0≤H n
  mono : StrictMono H
  top : Tendsto H atTop atTop

def step (C : Clock) (n : ℕ) := C.H (n+1)-C.H n

theorem step_pos (C : Clock) (n : ℕ) : 0<step C n :=
  sub_pos.mpr (C.mono (Nat.lt_succ_self _))

def survival (C : Clock) (t : ℝ) (n : ℕ) := exp (-t*C.H n)
def mass (C : Clock) (t : ℝ) (n : ℕ) := survival C t n-survival C t (n+1)
def rateWeight (C : Clock) (t : ℝ) (n : ℕ) := t*step C n*survival C t (n+1)
def Q (C : Clock) (a : ℕ→ℝ) (t : ℝ) := ∑' n, mass C t n*a n
def Delta (C : Clock) (a : ℕ→ℝ) (t : ℝ) := ∑' n, rateWeight C t n*a n

theorem survival_pos (C : Clock) (t : ℝ) (n : ℕ) : 0<survival C t n := exp_pos _
theorem survival_le_one (C : Clock) (t : ℝ) (ht : 0≤t) (n : ℕ) :
    survival C t n≤1 := exp_le_one_iff.mpr (by nlinarith [C.nonneg n])
theorem survival_tendsto_zero (C : Clock) (t : ℝ) (ht : 0<t) :
    Tendsto (survival C t) atTop (𝓝 0) := by
  have hh := C.top.const_mul_atTop ht
  apply (tendsto_exp_neg_atTop_nhds_zero.comp hh).congr
  intro n
  change exp (-(t*C.H n)) = exp (-t*C.H n)
  congr 1; ring

theorem mass_nonneg (C : Clock) (t : ℝ) (ht : 0≤t) (n : ℕ) : 0≤mass C t n := by
  apply sub_nonneg.mpr (exp_le_exp.mpr _)
  have := C.mono (Nat.lt_succ_self n)
  nlinarith

theorem sum_mass (C : Clock) (t : ℝ) (N : ℕ) :
    (∑ n∈range N,mass C t n) = survival C t 0-survival C t N := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ,ih,mass]; ring

theorem mass_hasSum (C : Clock) (t : ℝ) (ht : 0<t) :
    HasSum (mass C t) (survival C t 0) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (mass_nonneg C t ht.le) _).mpr
  simp_rw [sum_mass]
  simpa using tendsto_const_nhds.sub (survival_tendsto_zero C t ht)

theorem mass_tail (C : Clock) (t : ℝ) (ht : 0<t) (N : ℕ) :
    HasSum (fun n => mass C t (n+N)) (survival C t N) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => mass_nonneg C t ht.le _) _).mpr
  have heq : ∀ m : ℕ, (∑ n∈range m,mass C t (n+N)) =
      survival C t N-survival C t (m+N) := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih,mass]; ring
  simp_rw [heq]
  have hh := (survival_tendsto_zero C t ht).comp (tendsto_add_atTop_nat N)
  simpa using tendsto_const_nhds.sub hh

theorem weighted_mass_summable (C : Clock) (a : ℕ→ℝ) (ha : UnitSeq a) (t : ℝ) (ht : 0<t) :
    Summable (fun n => mass C t n*a n) := by
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (mass_nonneg C t ht.le n) (ha n).1)
    (fun n => mul_le_of_le_one_right (mass_nonneg C t ht.le n) (ha n).2)
    (mass_hasSum C t ht).summable

theorem Q_bounds (C : Clock) (a : ℕ→ℝ) (ha : UnitSeq a) (t : ℝ) (ht : 0<t) :
    0≤Q C a t ∧ Q C a t≤survival C t 0 := by
  refine ⟨tsum_nonneg (fun n => mul_nonneg (mass_nonneg C t ht.le n) (ha n).1),?_⟩
  rw [← (mass_hasSum C t ht).tsum_eq]
  exact (weighted_mass_summable C a ha t ht).tsum_le_tsum
    (fun n => mul_le_of_le_one_right (mass_nonneg C t ht.le n) (ha n).2)
      (mass_hasSum C t ht).summable

theorem rateWeight_nonneg (C : Clock) (t : ℝ) (ht : 0≤t) (n : ℕ) :
    0≤rateWeight C t n := mul_nonneg (mul_nonneg ht (step_pos C n).le)
      (survival_pos C t (n+1)).le

/-- Elementary endpoint rectangle bounds for the exponential increment. -/
theorem rate_le_mass (C : Clock) (t : ℝ) (ht : 0≤t) (n : ℕ) :
    rateWeight C t n≤mass C t n := by
  have he : exp (-t*C.H n) = exp (t*step C n)*exp (-t*C.H (n+1)) := by
    rw [← exp_add]; congr 1; unfold step; ring
  unfold rateWeight mass survival
  rw [he]
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t*step C n))
    (exp_pos (-t*C.H (n+1))).le
  linarith

theorem mass_le_left (C : Clock) (t : ℝ) (ht : 0≤t) (n : ℕ) :
    mass C t n ≤ t*step C n*survival C t n := by
  have he : exp (-t*C.H (n+1)) = exp (-t*step C n)*exp (-t*C.H n) := by
    rw [← exp_add]; congr 1; unfold step; ring
  unfold mass survival
  rw [he]
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t*step C n))
    (exp_pos (-t*C.H n)).le
  linarith

theorem weighted_rate_summable (C : Clock) (a : ℕ→ℝ) (ha : UnitSeq a) (t : ℝ) (ht : 0<t) :
    Summable (fun n => rateWeight C t n*a n) := by
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (rateWeight_nonneg C t ht.le n) (ha n).1)
    (fun n => mul_le_mul_of_nonneg_right (rate_le_mass C t ht.le n) (ha n).1)
      (weighted_mass_summable C a ha t ht)

theorem Delta_le_Q (C : Clock) (a : ℕ→ℝ) (ha : UnitSeq a) (t : ℝ) (ht : 0<t) :
    0≤Delta C a t ∧ Delta C a t≤Q C a t := by
  refine ⟨tsum_nonneg (fun n => mul_nonneg (rateWeight_nonneg C t ht.le n) (ha n).1),?_⟩
  exact (weighted_rate_summable C a ha t ht).tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_right (rate_le_mass C t ht.le n) (ha n).1)
    (weighted_mass_summable C a ha t ht)

theorem Delta_bounds (C : Clock) (a : ℕ→ℝ) (ha : UnitSeq a) (t : ℝ) (ht : 0<t) :
    0≤Delta C a t ∧ Delta C a t≤1 :=
  ⟨(Delta_le_Q C a ha t ht).1,
    (Delta_le_Q C a ha t ht).2.trans ((Q_bounds C a ha t ht).2.trans (survival_le_one C t ht.le 0))⟩

def oneSeq : ℕ→ℝ := fun _ => 1
theorem oneUnit : UnitSeq oneSeq := fun _ => ⟨by norm_num [oneSeq],by norm_num [oneSeq]⟩

theorem Q_one (C : Clock) (t : ℝ) (ht : 0<t) :
    Q C oneSeq t = survival C t 0 := by
  simp only [Q,oneSeq,mul_one]
  exact (mass_hasSum C t ht).tsum_eq

def compl (a : ℕ→ℝ) : ℕ→ℝ := fun n => 1-a n
theorem compl_unit (a : ℕ→ℝ) (ha : UnitSeq a) : UnitSeq (compl a) :=
  fun n => ⟨sub_nonneg.mpr (ha n).2,by unfold compl; linarith [(ha n).1]⟩

theorem Q_compl (C : Clock) (a : ℕ→ℝ) (ha : UnitSeq a) (t : ℝ) (ht : 0<t) :
    Q C a t + Q C (compl a) t = Q C oneSeq t := by
  rw [Q,Q,Q,← Summable.tsum_add (weighted_mass_summable C a ha t ht)
    (weighted_mass_summable C _ (compl_unit a ha) t ht)]
  congr 1; funext n; unfold compl oneSeq; ring

theorem Delta_compl (C : Clock) (a : ℕ→ℝ) (ha : UnitSeq a) (t : ℝ) (ht : 0<t) :
    Delta C a t + Delta C (compl a) t = Delta C oneSeq t := by
  rw [Delta,Delta,Delta,← Summable.tsum_add (weighted_rate_summable C a ha t ht)
    (weighted_rate_summable C _ (compl_unit a ha) t ht)]
  congr 1; funext n; unfold compl oneSeq; ring

theorem Q_prefix_le (C : Clock) (a : ℕ→ℝ) (ha : UnitSeq a) (t : ℝ) (ht : 0<t) (N : ℕ) :
    (∑ n∈range N,mass C t n*a n)≤Q C a t :=
  (weighted_mass_summable C a ha t ht).sum_le_tsum _ (fun n _ => mul_nonneg (mass_nonneg C t ht.le n) (ha n).1)

end
end Density
