import Model
import Mathlib.Analysis.SpecificLimits.Fibonacci
open Filter Topology
namespace CSS
lemma third_data (h : ℕ) :
    rem (1/3) (2*h) = 1/3 ∧
    pair (idx (1/3) (2*h)) = (Nat.fib (2*h+2),Nat.fib (2*h+1)) := by
  have hx : (0:ℝ) ≤ 1/3 := by norm_num
  induction h with
  | zero =>
    rw [Nat.mul_zero,idx_zero hx (by norm_num)]
    have hk : k (1/3) 0 = 0 := Nat.floor_eq_zero.mpr (by norm_num)
    simp only [rem,pow_zero,one_mul,hk,Nat.cast_zero,sub_zero,pair_one,Nat.reduceAdd,Nat.fib_two,Nat.fib_one,and_self]
  | succ h ih =>
    have e : digit (1/3) (2*h) = false := by unfold digit; rw [ih.1]; norm_num
    have eo : rem (1/3) (2*h+1) = 2/3 := by rw [rem_step hx,e,ih.1]; norm_num
    have o : digit (1/3) (2*h+1) = true := by unfold digit; rw [eo]; norm_num
    rw [show 2*(h+1)=2*h+1+1 by omega]
    constructor
    · rw [rem_step hx,o,eo]; norm_num
    · rw [idx_step hx,idx_step hx,e,o]
      simp only [Bool.false_eq_true,if_false,if_true,Nat.add_zero,pair_odd,pair_even,ih.2,step]
      have hh : Nat.fib (2*h+3) = Nat.fib (2*h+1) + Nat.fib (2*h+2) :=
        Nat.fib_add_two (n := 2*h+1)
      have ht : Nat.fib (2*h+4) = Nat.fib (2*h+2) + Nat.fib (2*h+3) :=
        Nat.fib_add_two (n := 2*h+2)
      apply Prod.ext
      · change Nat.fib (2*h+2) + (Nat.fib (2*h+2) + Nat.fib (2*h+1)) = Nat.fib (2*h+4)
        omega
      · change Nat.fib (2*h+2) + Nat.fib (2*h+1) = Nat.fib (2*h+3)
        omega
theorem third_even (h : ℕ) : f (2*h) (1/3) = 1 := by
  rw [f,stern,(third_data h).2]
  exact div_self (by exact_mod_cast (Nat.fib_pos.mpr (by omega : 0<2*h+2)).ne')
theorem third_odd (h : ℕ) : f (2*h+1) (1/3) =
    (Nat.fib (2*h+2):ℝ)/Nat.fib (2*h+3) := by
  have e : digit (1/3) (2*h) = false := by unfold digit; rw [(third_data h).1]; norm_num
  rw [f,stern,idx_step (by norm_num : (0:ℝ) ≤ 1/3),e]
  simp only [Bool.false_eq_true,if_false,Nat.add_zero,pair_even,(third_data h).2,step]
  <;> rfl
lemma third_even_limit : Tendsto (fun h => f (2*h) (1/3)) atTop (𝓝 1) := by
  simp_rw [third_even]
  exact tendsto_const_nhds
lemma third_odd_limit : Tendsto (fun h => f (2*h+1) (1/3)) atTop (𝓝 (phi⁻¹)) := by
  rw [show phi⁻¹ = -Real.goldenConj from Real.inv_goldenRatio]
  simp_rw [third_odd]
  exact tendsto_fib_div_fib_succ_atTop.comp (show Tendsto (fun h : ℕ => 2*h+2) atTop atTop from
    tendsto_atTop.2 fun n => eventually_atTop.2 ⟨n,fun j hj => by omega⟩)
end CSS
