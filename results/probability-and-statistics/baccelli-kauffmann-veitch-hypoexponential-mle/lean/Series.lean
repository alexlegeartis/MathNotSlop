import Coeff
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Pow
open Set Filter Topology
namespace BKV
noncomputable section
/-- The i-th derivative series of the even hyperbolic sine quotient. -/
def A (i : ℕ) (z : ℝ) : ℝ := ∑' n : ℕ,c i n*z^n
lemma summable_A (i : ℕ) (z : ℝ) : Summable (fun n => c i n*z^n) := by
  apply Summable.of_norm_bounded (Real.summable_pow_div_factorial |z|)
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (c_pos i n)]
  simpa only [one_div,mul_comm,div_eq_mul_inv,inv_mul_cancel₀,mul_one] using mul_le_mul_of_nonneg_right (c_bound i n) (pow_nonneg (abs_nonneg z) n)
lemma A_pos (i : ℕ) {z : ℝ} (hz : 0≤z) : 0<A i z := by
  unfold A
  rw [(summable_A i z).tsum_eq_zero_add]
  simp only [pow_zero,mul_one]
  exact add_pos_of_pos_of_nonneg (c_pos i 0) (tsum_nonneg fun n => mul_nonneg (c_pos i _).le (pow_nonneg hz _))
lemma A_decreasing (i : ℕ) {z : ℝ} (hz : 0≤z) : A (i+1) z≤A i z :=
  (summable_A (i+1) z).tsum_le_tsum (fun n => mul_le_mul_of_nonneg_right (c_decreasing i n) (pow_nonneg hz _)) (summable_A i z)
lemma A_le (i : ℕ) {z : ℝ} (hz : 0≤z) : A i z≤A 0 z := by
  induction i with
  | zero => rfl
  | succ i ih => exact (A_decreasing i hz).trans ih
lemma A_zero (i : ℕ) : A i 0=c i 0 := by
  unfold A
  rw [tsum_eq_single 0]
  · simp
  · intro j hj
    simp [zero_pow hj]
lemma A_initial : A 0 0=1 ∧ A 1 0=1/6 ∧ A 2 0=1/60 := by simpa only [A_zero] using c_initial
set_option maxHeartbeats 800000 in
lemma A_deriv (i : ℕ) (z : ℝ) : HasDerivAt (A i) (A (i+1) z) z := by
  let R := |z|+1
  have hR : 0<R := by positivity
  let f : ℕ→ℝ→ℝ := fun n y => c i n*y^n
  let f' : ℕ→ℝ→ℝ := fun n => Nat.casesOn n (fun _ => 0) (fun m y => c (i+1) m*y^m)
  let u : ℕ→ℝ := fun n => Nat.casesOn n 0 (fun m => R^m/(m.factorial:ℝ))
  have hu : Summable u := by
    apply (summable_nat_add_iff 1).1
    change Summable (fun n : ℕ => R^n/(n.factorial:ℝ))
    exact Real.summable_pow_div_factorial R
  have hd (n : ℕ) (y : ℝ) : HasDerivAt (f n) (f' n y) y := by
    cases n with
    | zero => simp [f,f']; exact hasDerivAt_const _ _
    | succ n =>
      have H := (hasDerivAt_pow (n+1) y).const_mul (c i (n+1))
      change HasDerivAt (fun t : ℝ => c i (n+1)*t^(n+1)) (c (i+1) n*y^n) y
      have he : c (i+1) n*y^n=c i (n+1)*((↑(n+1):ℝ)*y^(n+1-1)) := by
        rw [c_deriv]
        simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
        ring
      rw [he]
      exact H
  have hb (n : ℕ) (y : ℝ) (hy : y∈Ioo (-R) R) : ‖f' n y‖≤u n := by
    cases n with
    | zero => simp [f',u]
    | succ n =>
      have hy' : |y|≤R := abs_le.mpr ⟨hy.1.le,hy.2.le⟩
      change ‖c (i+1) n*y^n‖≤R^n/(n.factorial:ℝ)
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (c_pos _ _),abs_pow]
      calc
        _ ≤ (1/(n.factorial:ℝ))*R^n := mul_le_mul (c_bound _ _) (pow_le_pow_left₀ (abs_nonneg _) hy' _) (pow_nonneg (abs_nonneg _) _) (by positivity)
        _ = _ := by ring
  have hz : z∈Ioo (-R) R := by
    unfold R
    constructor <;> linarith [neg_abs_le z,le_abs_self z]
  have H := hasDerivAt_tsum_of_isPreconnected (g:=f) (g':=f') (y₀:=z) (y:=z) hu isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
    (fun n y _ => hd n y) hb hz (summable_A i z) hz
  have hsum : Summable (fun n => f' n z) := by
    apply (summable_nat_add_iff 1).1
    change Summable (fun n : ℕ => c (i+1) n*z^n)
    exact summable_A (i+1) z
  have he : (∑' n,f' n z)=A (i+1) z := by
    rw [hsum.tsum_eq_zero_add]
    simp [f',A]
  rw [he] at H
  exact H
lemma A_cont (i : ℕ) : Continuous (A i) := continuous_iff_continuousAt.2 (fun z => (A_deriv i z).continuousAt)
end
end BKV
