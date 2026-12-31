import Env
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset MeasureTheory
namespace Junk
noncomputable section

theorem conv_step_enn (p q r : Law ℤ) (hp : ∀ k, p k=conv q r k) (k : ℤ) :
    ENNReal.ofReal (p k)=∑' j : ℤ, ENNReal.ofReal (q (k-j))*ENNReal.ofReal (r j) := by
  have H : Summable (fun j : ℤ => q j*r (k-j)) :=
    q.summable.of_nonneg_of_le (fun j => mul_nonneg (q.nonneg j) (r.nonneg _))
      (fun j => mul_le_of_le_one_right (q.nonneg j) (r.le_one _))
  rw [hp,conv,ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (q.nonneg j) (r.nonneg _)) H]
  simp_rw [ENNReal.ofReal_mul (q.nonneg _)]
  rw [← (Equiv.subLeft k).tsum_eq (fun j : ℤ => ENNReal.ofReal (q j)*ENNReal.ofReal (r (k-j)))]
  simp

def prepend {n : ℕ} (a : ℤ) (x : Increments n) : Increments (n+1) := Fin.cons a x

theorem prepend_sub {n : ℕ} (a b : ℤ) (x y : Increments n) :
    prepend a x - prepend b y = prepend (a-b) (x-y) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [prepend,Pi.sub_apply]

theorem pathMass_prepend {n : ℕ} (p : Law ℤ) (a : ℤ) (x : Increments n) :
    pathMass p (prepend a x)=ENNReal.ofReal (p a)*pathMass p x := pathMass_cons n p a x

theorem tsum_prepend {n : ℕ} (f : Increments (n+1)→ℝ≥0∞) :
    (∑' a, f a)=∑' x : ℤ, ∑' b : Increments n, f (prepend x b) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1)=>ℤ)).tsum_eq f]
  exact ENNReal.tsum_prod'

/-- The probability law of independent increments of convolution law p
    is the pointwise sum law of the independent q and r increment vectors. -/
theorem pathMass_conv (p q r : Law ℤ) (hp : ∀ k, p k=conv q r k) (n : ℕ)
    (a : Increments n) :
    pathMass p a=∑' b : Increments n, pathMass q (a-b)*pathMass r b := by
  induction n with
  | zero => simp [pathMass]
  | succ n ih =>
    let x := a 0
    let d : Increments n := Fin.tail a
    have e : prepend x d=a := Fin.cons_self_tail a
    rw [← e,pathMass_prepend,conv_step_enn p q r hp,ih d,tsum_prepend]
    simp_rw [prepend_sub,pathMass_prepend]
    rw [← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro j
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro b
    ac_rfl

theorem pos_add {n : ℕ} (a b : Increments n) (s : Fin n) :
    pos (a+b) s = pos a s+pos b s := by
  simp [pos,Pi.add_apply,Finset.sum_add_distrib]

theorem energy_shift {n : ℕ} (W : Env n) (a b : Increments n) :
    pathEnergy W (a+b)=pathEnergy (envShift (pos b) W) a := by
  simp [pathEnergy,envShift,pos_add]

/-- Exact source path-convolution identity, derived for arbitrary probability
    increment laws and any finite positive (indeed nonnegative) horizon. -/
theorem partition_conv {n : ℕ} (p q r : Law ℤ) (hp : ∀ k, p k=conv q r k) (W : Env n) :
    partition p W=∑' b : Increments n,pathMass r b*partition q (envShift (pos b) W) := by
  unfold partition
  simp_rw [pathMass_conv p q r hp n,← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro b
  rw [← ENNReal.tsum_mul_left]
  rw [← (Equiv.addRight b).tsum_eq (fun a : Increments n => pathMass q (a-b)*pathMass r b*pathEnergy W a)]
  apply tsum_congr
  intro a
  change pathMass q (a+b-b)*pathMass r b*pathEnergy W (a+b)=_
  rw [add_sub_cancel_right,energy_shift]
  ac_rfl

end
end Junk

