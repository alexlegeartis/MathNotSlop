import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Ring
open Finset
namespace ComplexWalk
noncomputable def wt (P : ℕ → ℂ) (n : ℕ) :=
  ∑ j ∈ range n, ((n-j:ℕ):ℂ)*P j
lemma weighted (P : ℕ → ℂ) {z p : ℂ} (hz : ‖z‖<1)
    (hp : HasSum (fun n : ℕ => P n*z^n) p) :
    HasSum (fun n : ℕ => wt P n*z^n) (p*(z/(1-z)^2)) := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one hz
  have hc := hasSum_sum_range_mul_of_summable_norm' hp.summable.norm hp.summable
    h.summable.norm h.summable
  rw [hp.tsum_eq,h.tsum_eq] at hc
  convert! hc using 1
  funext n
  rw [wt,sum_mul,sum_range_succ]
  simp only [Nat.sub_self,Nat.cast_zero,zero_mul,mul_zero,add_zero]
  apply sum_congr rfl
  intro j hj
  calc
    _ = ((n-j:ℕ):ℂ)*P j*(z^j*z^(n-j)) := by rw [← pow_add,Nat.add_sub_of_le (mem_range.mp hj).le]
    _ = _ := by ring
lemma coeffA (P : ℕ → ℂ) (s : ℂ) {z p : ℂ} (hz : ‖z‖<1)
    (hp : HasSum (fun n : ℕ => P n*z^n) p) :
    HasSum (fun n : ℕ => ((n:ℂ)-2*s^2*wt P n)*z^n)
      (z/(1-z)^2*(1-2*s^2*p)) := by
  convert! (hasSum_coe_mul_geometric_of_norm_lt_one hz).sub
    ((weighted P hz hp).mul_left (2*s^2)) using 1
  · funext n; ring
  · ring
lemma coeffB (P : ℕ → ℂ) (s : ℂ) {z p : ℂ} (hz : ‖z‖<1)
    (hp : HasSum (fun n : ℕ => P n*z^n) p) :
    HasSum (fun n : ℕ => ((n:ℂ)-2*s^2*wt P (n-1))*z^n)
      (z/(1-z)^2*(1-2*s^2*z*p)) := by
  have h : HasSum (fun n : ℕ => wt P (n-1)*z^n) (p*(z/(1-z)^2)*z) := by
    apply (hasSum_nat_add_iff' 1).mp
    simpa [pow_succ,wt,mul_assoc] using (weighted P hz hp).mul_right z
  convert! (hasSum_coe_mul_geometric_of_norm_lt_one hz).sub (h.mul_left (2*s^2)) using 1
  · funext n; ring
  · ring
end ComplexWalk
namespace ComplexWalk
lemma cast_wt (P : ℕ → ℝ) (n : ℕ) :
    wt (fun j => (P j:ℂ)) n = ((∑ j ∈ Finset.range n, ((n-j:ℕ):ℝ)*P j : ℝ):ℂ) := by
  simp [wt]
end ComplexWalk
