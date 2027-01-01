import Approx
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Filter Set Finset Real
open scoped Topology
namespace Density

noncomputable section

def weight (α : ℝ) (n : ℕ) : ℝ := ((n:ℝ)+1)^α
def H (α : ℝ) (n : ℕ) : ℝ := ∑ i∈range n, weight α i

theorem weight_pos (α : ℝ) (n : ℕ) : 0<weight α n := rpow_pos_of_pos (by positivity) _
theorem H_succ (α : ℝ) (n : ℕ) : H α (n+1)=H α n+weight α n := by simp [H,sum_range_succ]

theorem H_nonneg (α : ℝ) (n : ℕ) : 0≤H α n := sum_nonneg fun i _ => (weight_pos α i).le

theorem H_mono (α : ℝ) : StrictMono (H α) :=
  strictMono_nat_of_lt_succ fun n => by rw [H_succ]; linarith [weight_pos α n]

theorem weight_ge_harmonic (α : ℝ) (hα : -1≤α) (n : ℕ) :
    1/((n:ℝ)+1)≤weight α n := by
  rw [one_div,← rpow_neg_one]
  exact rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hα

theorem H_top (α : ℝ) (hα : -1≤α) : Tendsto (H α) atTop atTop := by
  apply tendsto_atTop_mono _ Real.tendsto_sum_range_one_div_nat_succ_atTop
  intro n
  exact sum_le_sum fun i _ => weight_ge_harmonic α hα i

def actualClock (α : ℝ) (hα : -1≤α) : Clock :=
  ⟨H α,H_nonneg α,H_mono α,H_top α hα⟩

@[simp] theorem step_actual (α : ℝ) (hα : -1≤α) (n : ℕ) :
    step (actualClock α hα) n=weight α n := by
  change H α (n+1)-H α n = _
  rw [H_succ]; ring

theorem natPlus_top : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
  exact tendsto_atTop_mono (fun n => by linarith : ∀ n : ℕ, (n:ℝ)≤(n:ℝ)+1) tendsto_natCast_atTop_atTop

theorem one_div_nat_tendsto : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => ((n:ℝ)+1)) atTop atTop :=
    natPlus_top
  simp only [one_div]
  change Tendsto ((fun n : ℕ => (n:ℝ)+1)⁻¹) atTop (𝓝 0)
  exact hh.inv_tendsto_atTop

theorem one_div_nat_punctured : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝[≠] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨one_div_nat_tendsto,Eventually.of_forall fun _ => ne_of_gt (by positivity)⟩

/-- Slope at 1 on the increment of a positive integer. -/
theorem clockSlope {f : ℝ→ℝ} {a : ℝ} (hf : HasDerivAt f a 1) {u : ℕ→ℝ}
    (hu : Tendsto u atTop (𝓝[≠] (0:ℝ))) :
    Tendsto (fun n => (f (1+u n)-f 1)/u n) atTop (𝓝 a) := by
  simpa only [smul_eq_mul,div_eq_inv_mul,Function.comp_def] using
    (hasDerivAt_iff_tendsto_slope_zero.mp hf).comp hu

theorem clockPower (q : ℝ) : HasDerivAt (fun x : ℝ => x^q) q 1 := by
  simpa using (Real.hasDerivAt_rpow_const (x:=(1:ℝ)) (p:=q) (Or.inl one_ne_zero))

def powerClock (q : ℝ) (hq : 0<q) : Clock where
  H n := ((n:ℝ)+1)^q/q
  nonneg n := div_nonneg (rpow_nonneg (by positivity) _) hq.le
  mono := by
    intro m n hmn
    apply (div_lt_div_iff_of_pos_right hq).mpr
    apply rpow_lt_rpow (by positivity) (by exact_mod_cast Nat.add_lt_add_right hmn 1) hq
  top := by
    have hh : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      natPlus_top
    exact ((tendsto_rpow_atTop hq).comp hh).atTop_div_const hq

def logClock : Clock where
  H n := log ((n:ℝ)+1)
  nonneg n := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  mono := by
    intro m n hmn
    apply log_lt_log (by positivity)
    exact_mod_cast Nat.add_lt_add_right hmn 1
  top := by
    exact tendsto_log_atTop.comp (natPlus_top)

theorem power_step_ratio (q : ℝ) (hq : 0<q) :
    Tendsto (fun n => step (powerClock q hq) n/weight (q-1) n) atTop (𝓝 1) := by
  have hs := (clockSlope (clockPower q) one_div_nat_punctured).div_const q
  have hlim : q/q=1 := div_self hq.ne'
  rw [hlim] at hs
  apply hs.congr
  intro n
  let x : ℝ := (n:ℝ)+1
  have hx : 0<x := by dsimp [x]; positivity
  have hx1 : x*(1+1/x)=x+1 := by field_simp
  have hp : (x+1)^q=x^q*(1+1/x)^q := by rw [← hx1,mul_rpow hx.le (by positivity)]
  have hw : x^q=x^(q-1)*x := by
    rw [← rpow_add_one hx.ne']; congr 1; ring
  simp only [step,powerClock,weight,Nat.cast_add,Nat.cast_one]
  change (((1+1/x)^q-(1:ℝ)^q)/(1/x))/q = (((x+1)^q/q-x^q/q)/(x^(q-1)))
  rw [hp,hw,one_rpow]
  field_simp [hx.ne',hq.ne',(rpow_pos_of_pos hx (q-1)).ne']
  <;> ring

theorem log_step_ratio :
    Tendsto (fun n => step logClock n/weight (-1) n) atTop (𝓝 1) := by
  have hs := clockSlope (by simpa using Real.hasDerivAt_log (x:=(1:ℝ)) one_ne_zero) one_div_nat_punctured
  apply hs.congr
  intro n
  let x : ℝ := (n:ℝ)+1
  have hx : 0<x := by dsimp [x]; positivity
  have hx1 : x*(1+1/x)=x+1 := by field_simp
  simp only [step,logClock,weight,Nat.cast_add,Nat.cast_one]
  change (log (1+1/x)-log 1)/(1/x) = (log (x+1)-log x)/(x^(-1:ℝ))
  have hl : log (x+1)-log x=log (1+1/x) := by
    rw [← hx1,log_mul hx.ne' (by positivity)]
    ring
  rw [hl,log_one,sub_zero,rpow_neg_one,one_div]

end
end Density
