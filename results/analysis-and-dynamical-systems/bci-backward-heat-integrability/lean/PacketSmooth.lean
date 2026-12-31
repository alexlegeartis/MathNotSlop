import AffineSmooth
open scoped ENNReal NNReal Topology BigOperators
open MeasureTheory Filter Set
namespace BCI
noncomputable section
theorem packet_smooth (a r ω c : ℝ) : ContDiff ℝ ⊤ (packet a r ω c) := by
  unfold packet; fun_prop
theorem packet_eq_aff (a r ω c : ℝ) :
    packet a r ω c = fun x => a*(affG r c x*affC ω c x) := by
  funext x
  have heq : -(r⁻¹*(x-c))^2 = -(x-c)^2/r^2 := by ring
  unfold packet affG affC Gaus
  rw [heq]
  ring
theorem packet_derivative (a r ω c : ℝ) (m : ℕ) (x : ℝ) :
    iteratedDeriv m (packet a r ω c) x = a *
      ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ)*iteratedDeriv i (affG r c) x *
        iteratedDeriv (m-i) (affC ω c) x := by
  rw [packet_eq_aff, iteratedDeriv_const_mul_field]
  rw [iteratedDeriv_fun_mul ((affG_smooth r c).of_le (by simp)).contDiffAt
    ((affC_smooth ω c).of_le (by simp)).contDiffAt]
def PB (m : ℕ) : ℝ := ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ)*GB i
theorem PB_nonneg (m : ℕ) : 0 ≤ PB m :=
  Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (GB_nonneg i)
theorem packet_deriv_bound {a r ω : ℝ} (ha : 0 ≤ a) (hr : 1 ≤ r)
    (hω : 1 ≤ ω) (c : ℝ) (m : ℕ) (x : ℝ) :
    |iteratedDeriv m (packet a r ω c) x| ≤ a * (PB m*ω^m) := by
  rw [packet_derivative,abs_mul,abs_of_nonneg ha]
  apply mul_le_mul_of_nonneg_left _ ha
  unfold PB
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]
  have h1 := affG_bound hr c i x
  have h2 := (affC_bound (zero_le_one.trans hω) c (m-i) x).trans
    (pow_le_pow_right₀ hω (Nat.sub_le _ _))
  have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) (m.choose i))
  exact mul_le_mul h3 h2 (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (GB_nonneg i))
theorem packet_deriv_decay (a : ℝ) {r ω : ℝ} (hr : 0 < r) (hω : 0 ≤ ω)
    (c : ℝ) (m : ℕ) : Tendsto (iteratedDeriv m (packet a r ω c)) (cocompact ℝ) (𝓝 0) := by
  have hterm (i : ℕ) : Tendsto (fun x =>
      (m.choose i : ℝ)*iteratedDeriv i (affG r c) x*iteratedDeriv (m-i) (affC ω c) x)
      (cocompact ℝ) (𝓝 0) := by
    have hg := (affG_decay hr c i).norm.const_mul ((m.choose i : ℝ)*ω^(m-i))
    apply squeeze_zero_norm (a := fun x => ((m.choose i : ℝ)*ω^(m-i))*‖iteratedDeriv i (affG r c) x‖) _
      (by simpa only [norm_zero,mul_zero] using hg)
    intro x
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]
    calc
      _ ≤ (m.choose i : ℝ) * |iteratedDeriv i (affG r c) x| * ω^(m-i) :=
        mul_le_mul_of_nonneg_left (affC_bound hω c (m-i) x) (by positivity)
      _ = _ := by ring
  have hsum : Tendsto (fun x => ∑ i ∈ Finset.range (m+1),
      (m.choose i : ℝ)*iteratedDeriv i (affG r c) x*iteratedDeriv (m-i) (affC ω c) x)
      (cocompact ℝ) (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (m+1)) (fun i _ => hterm i)
  have heq : iteratedDeriv m (packet a r ω c) = fun x => a *
      ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ)*iteratedDeriv i (affG r c) x*
        iteratedDeriv (m-i) (affC ω c) x := funext (packet_derivative a r ω c m)
  rw [heq]
  simpa only [mul_zero] using hsum.const_mul a
end
end BCI
