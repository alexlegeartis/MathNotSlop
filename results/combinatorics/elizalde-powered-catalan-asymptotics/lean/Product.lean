import Count
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
namespace PoweredCatalan
open scoped BigOperators
open Finset Filter Topology
noncomputable section

/-- The coefficient of z^d of the finite product ∏_{i=0}^{m-1}(1-i z)⁻¹.
The triangular sum recurrence is the coefficient version of adding the final factor. -/
def P : ℕ→ℕ→ℕ
  | 0,_ => 1
  | d+1,m => ∑ i∈range m,i*P d (i+1)
lemma P0 (m:ℕ) : P 0 m=1 := rfl
lemma P_zero (d:ℕ) : P (d+1) 0=0 := by simp [P]
lemma P_step (d m:ℕ) : P (d+1) (m+1)=P (d+1) m + m*P d (m+1) := by
  simp only [P,sum_range_succ]
lemma P_bound (d m:ℕ) : P d m≤m^(2*d) := by
  induction d generalizing m with
  | zero=>simp [P]
  | succ d ih=>
    change (∑ i∈range m,i*P d (i+1))≤_
    calc
      _ ≤ ∑ _∈range m,m*(m^(2*d)) := by
        apply sum_le_sum
        intro i hi
        have h := mem_range.mp hi
        exact Nat.mul_le_mul h.le ((ih (i+1)).trans (Nat.pow_le_pow_left (by omega) _))
      _ = _ := by simp [sum_const,nsmul_eq_mul,card_range,show 2*(d+1)=2*d+2 by omega,pow_add];ring

lemma one_add_le_pow2 (k:ℕ) : k+1≤2^k := by
  induction k with
  | zero=>simp
  | succ k ih=>rw [pow_succ];omega

lemma summable_P (d j:ℕ) : Summable (fun k:ℕ=>(P d (j+k):ℝ)/(k.factorial:ℝ)) := by
  have hs := (Real.summable_pow_div_factorial ((2:ℝ)^(2*d))).mul_left ((j+1:ℝ)^(2*d))
  refine hs.of_nonneg_of_le (fun _=>by positivity) ?_
  intro k
  have hk : (j+k:ℕ)≤(j+1)*2^k := by
    exact (by nlinarith : j+k≤(j+1)*(k+1)).trans (Nat.mul_le_mul_left _ (one_add_le_pow2 k))
  have H : (P d (j+k):ℝ)≤((j+1:ℝ)^(2*d))*(((2:ℝ)^(2*d))^k) := by
    have h := (P_bound d (j+k)).trans (Nat.pow_le_pow_left hk _)
    exact_mod_cast (by simpa only [mul_pow,←pow_mul,mul_comm k (2*d)] using h)
  simpa only [mul_div_assoc] using div_le_div_of_nonneg_right H (Nat.cast_nonneg _)

def Q (d j:ℕ) : ℝ := ∑' k:ℕ,(P d (j+k):ℝ)/(k.factorial:ℝ)
lemma Q_const (j:ℕ) : Q 0 j=Real.exp 1 := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  simp [Q,P]
lemma Q_nonneg (d j:ℕ) : 0≤Q d j := tsum_nonneg (fun _=>by positivity)

lemma shift_term (d j k:ℕ) : ((k+1:ℕ):ℝ)*((P d (j+(k+1)):ℝ)/((k+1).factorial:ℝ)) =
    (P d (j+1+k):ℝ)/(k.factorial:ℝ) := by
  rw [show j+(k+1)=j+1+k by omega,Nat.factorial_succ,Nat.cast_mul]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),show ((k+1:ℕ):ℝ)≠0 by positivity]

lemma weighted_summable (d j:ℕ) : Summable (fun k:ℕ=>(k:ℝ)*((P d (j+k):ℝ)/(k.factorial:ℝ))) :=
  (summable_nat_add_iff 1).mp ((summable_P d (j+1)).congr (fun k=>(shift_term d j k).symm))

lemma Q_shift (d j:ℕ) :
    (∑' k:ℕ, (k:ℝ)*((P d (j+k):ℝ)/(k.factorial:ℝ)))=Q d (j+1) := by
  let A (k:ℕ) : ℝ := (k:ℝ)*((P d (j+k):ℝ)/(k.factorial:ℝ))
  have hs : Summable (fun k:ℕ=> A (k+1)) :=
    (summable_P d (j+1)).congr (fun k=>(shift_term d j k).symm)
  change (∑' k,A k)=_
  rw [tsum_eq_zero_add' hs]
  have h0 : A 0=0 := by simp [A]
  rw [h0,zero_add]
  unfold Q
  apply tsum_congr; intro k; exact shift_term d j k

theorem Q_step (d j:ℕ) : Q (d+1) (j+1)=Q (d+1) j+(j:ℝ)*Q d (j+1)+Q d (j+2) := by
  have he (k:ℕ) : (P (d+1) (j+1+k):ℝ)/(k.factorial:ℝ) =
    (P (d+1) (j+k):ℝ)/(k.factorial:ℝ)+(j:ℝ)*((P d (j+1+k):ℝ)/(k.factorial:ℝ))+
    (k:ℝ)*((P d (j+1+k):ℝ)/(k.factorial:ℝ)) := by
    rw [show j+1+k=j+k+1 by omega,P_step,Nat.cast_add,Nat.cast_mul,Nat.cast_add,
      show j+k+1=j+1+k by omega]
    ring
  calc
    _ = (∑' k:ℕ, (((P (d+1) (j+k):ℝ)/(k.factorial:ℝ)+(j:ℝ)*((P d (j+1+k):ℝ)/(k.factorial:ℝ)))+
           (k:ℝ)*((P d (j+1+k):ℝ)/(k.factorial:ℝ)))) := tsum_congr he
    _ = _ := by
      rw [Summable.tsum_add ((summable_P (d+1) j).add ((summable_P d (j+1)).mul_left _)) (weighted_summable d (j+1)),
          Summable.tsum_add (summable_P (d+1) j) ((summable_P d (j+1)).mul_left _),
          tsum_mul_left,Q_shift]
      rfl
end
end PoweredCatalan
