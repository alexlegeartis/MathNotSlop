import Finite
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Finset Function
open scoped Classical ENNReal BigOperators
namespace PS

def coin : Measure Bool := (1/2:ℝ≥0∞) • Measure.count

instance coin_prob : IsProbabilityMeasure coin := by
  constructor
  unfold coin
  rw [Measure.smul_apply,smul_eq_mul,←Finset.coe_univ,Measure.count_apply_finset,Finset.card_univ,Fintype.card_bool]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem coin_singleton (b : Bool) : coin {b}=1/2 := by simp [coin,Measure.smul_apply,smul_eq_mul]

def coinStream : Measure (ℕ→Bool) := Measure.infinitePi (fun _ : ℕ=>coin)
instance stream_prob : IsProbabilityMeasure coinStream := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ=>coin)))

def prefixLaw (n : ℕ) : Measure (Fin n→Bool) := Measure.pi (fun _ : Fin n=>coin)
instance prefix_prob (n : ℕ) : IsProbabilityMeasure (prefixLaw n) := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n=>coin)))

theorem coin_coord (i : ℕ) : coinStream.map (fun ω : ℕ→Bool=>ω i)=coin := Measure.infinitePi_map_eval _ _
theorem coin_indep : iIndepFun (fun (i : ℕ) (ω : ℕ→Bool)=>ω i) coinStream := by
  exact iIndepFun_infinitePi (X:=fun _ (b:Bool)=>b) (fun _=>measurable_id)

theorem prefix_meas (n : ℕ) : Measurable (initialBits n) := measurable_pi_lambda _ fun i=>measurable_pi_apply i.val

theorem prefix_map (n : ℕ) : coinStream.map (initialBits n)=prefixLaw n := by
  unfold coinStream prefixLaw initialBits
  exact (Measure.map_infinitePi_infinitePi_of_inj (P:=fun _ : ℕ=>coin) (f:=fun i : Fin n=>i.val) Fin.val_injective).trans
    (Measure.infinitePi_eq_pi _)

theorem prefix_singleton {n : ℕ} (u : Fin n→Bool) : prefixLaw n {u}=(1/2:ℝ≥0∞)^n := by
  unfold prefixLaw
  rw [Measure.pi_singleton]
  simp [coin_singleton]

theorem prefix_singleton_real {n : ℕ} (u : Fin n→Bool) : (prefixLaw n).real {u}=(1/2:ℝ)^n := by
  rw [measureReal_def,prefix_singleton,ENNReal.toReal_pow]
  congr 1; norm_num [ENNReal.toReal_div]

variable {S : Type*}
def survivalEvent (step : S→Bool→S) (hit : S→Prop) (s : S) (n : ℕ) : Set (ℕ→Bool) :=
  {ω | ¬hit (run step s ω n)}

theorem survival_meas (step : S→Bool→S) (hit : S→Prop) (s : S) (n : ℕ) : MeasurableSet (survivalEvent step hit s n) := by
  show MeasurableSet ((initialBits n) ⁻¹' {w : Fin n→Bool | ¬hit (finiteRun step s n w)})
  exact (prefix_meas n) MeasurableSet.of_discrete

theorem survival_mass (step : S→Bool→S) (hit : S→Prop) (s : S) (n : ℕ) :
    coinStream (survivalEvent step hit s n)=ENNReal.ofReal (avg step (live hit) n s) := by
  let B : Set (Fin n→Bool) := {w | ¬hit (finiteRun step s n w)}
  let f : (Fin n→Bool)→ℝ := fun w=>live hit (finiteRun step s n w)
  have hB : MeasurableSet B := MeasurableSet.of_discrete
  have heq : survivalEvent step hit s n=initialBits n ⁻¹' B := rfl
  rw [heq,←Measure.map_apply (prefix_meas n) hB,prefix_map]
  have htop : prefixLaw n B≠∞ := measure_ne_top _ _
  rw [←ENNReal.ofReal_toReal htop]
  apply congrArg ENNReal.ofReal
  change (prefixLaw n).real B=avg step (live hit) n s
  rw [←integral_indicator_one hB]
  have he : B.indicator (1 : (Fin n→Bool)→ℝ)=f := by
    ext w
    by_cases hw : hit (finiteRun step s n w) <;> simp [B,f,live,hw]
  rw [he]
  have hf : Integrable f (prefixLaw n) := by
    apply (integrable_const (1:ℝ)).mono' (measurable_of_countable f).aestronglyMeasurable
    exact ae_of_all _ (fun w=>by unfold f live; split <;> norm_num)
  rw [integral_fintype hf]
  simp_rw [prefix_singleton_real,smul_eq_mul,←mul_sum]
  change (1/2:ℝ)^n*(∑ w : Fin n→Bool,live hit (finiteRun step s n w))=avg step (live hit) n s
  rw [finiteRun_sum,←mul_assoc,←mul_pow]
  norm_num
end PS
