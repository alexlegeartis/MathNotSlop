import Dual
import PosPower
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
noncomputable section
open scoped ZeroAtInfty
open Filter Set Topology Finset
namespace GG
variable {𝕜 : Type*} [RCLike 𝕜]

def q (T : C0 𝕜 →L[𝕜] C0 𝕜) (n i j : ℕ) : ℝ :=
  RCLike.re (((T^n) (e 𝕜 j)) i)

theorem q_nonneg {T : C0 𝕜 →L[𝕜] C0 𝕜} (hp : Positive T) (n i j) :
    0 ≤ q T n i j := (pow_pos hp (pos_e j) n i).1

theorem q_real {T : C0 𝕜 →L[𝕜] C0 𝕜} (hp : Positive T) (n i j) :
    ((q T n i j : ℝ) : 𝕜) = ((T^n) (e 𝕜 j)) i :=
  pos_real (pow_pos hp (pos_e j) n) i

theorem q_norm {T : C0 𝕜 →L[𝕜] C0 𝕜} (hp : Positive T) (n i j) :
    ‖((T^n) (e 𝕜 j)) i‖ = q T n i j :=
  pos_norm (pow_pos hp (pos_e j) n) i

theorem q_le {T : C0 𝕜 →L[𝕜] C0 𝕜} (hp : Positive T) (hc : ‖T‖ ≤ 1) (n i j) :
    q T n i j ≤ 1 := by
  rw [←q_norm hp]
  exact (coord_le _ _).trans ((pow_bound hc _ n).trans_eq (norm_e j))

theorem q_zero (T : C0 𝕜 →L[𝕜] C0 𝕜) (i j : ℕ) :
    q T 0 i j = if i=j then 1 else 0 := by
  by_cases h : i=j <;> simp [q,h]

theorem ev_norm (i : ℕ) : ‖(ev i : C0 𝕜 →L[𝕜] 𝕜)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simpa using coord_le x i

theorem row_summable {T : C0 𝕜 →L[𝕜] C0 𝕜} (hp : Positive T) (n i : ℕ) :
    Summable (q T n i) := by
  let L := (ev i).comp (T^n)
  have E : (fun j => ‖L (e 𝕜 j)‖) = q T n i := funext (q_norm hp n i)
  rw [←E]
  exact coeff_summable L

theorem row_total {T : C0 𝕜 →L[𝕜] C0 𝕜} (hp : Positive T) (hc : ‖T‖ ≤ 1) (n i : ℕ) :
    ∑' j, q T n i j ≤ 1 := by
  let L := (ev i).comp (T^n)
  have E : (fun j => ‖L (e 𝕜 j)‖) = q T n i := funext (q_norm hp n i)
  rw [←E]
  refine (coeff_total L).trans ?_
  have H1 : ‖(ev i : C0 𝕜 →L[𝕜] 𝕜)‖ ≤ 1 := ev_norm i
  calc
    ‖L‖ ≤ ‖(ev i : C0 𝕜 →L[𝕜] 𝕜)‖ * ‖T^n‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul H1 (pow_opBound hc n) (ContinuousLinearMap.opNorm_nonneg (T^n)) zero_le_one
    _ = 1 := by norm_num

theorem q_recur {T : C0 𝕜 →L[𝕜] C0 𝕜} (hp : Positive T) (n i j : ℕ) :
    HasSum (fun k => q T 1 i k * q T n k j) (q T (n+1) i j) := by
  let L := (ev i).comp T
  have H := (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).hasSum (dual_hasSum L ((T^n) (e 𝕜 j)))
  have E : (fun k => RCLike.reCLM (((T^n) (e 𝕜 j)) k * L (e 𝕜 k))) =
      fun k => q T 1 i k * q T n k j := by
    funext k
    change RCLike.re (((T^n) (e 𝕜 j)) k * (T (e 𝕜 k)) i) = _
    rw [←q_real hp n k j]
    have K : (T (e 𝕜 k)) i = ((q T 1 i k : ℝ) : 𝕜) := by simpa using (q_real hp 1 i k).symm
    rw [K,←RCLike.ofReal_mul,RCLike.ofReal_re,mul_comm]
  rw [E] at H
  change HasSum _ (RCLike.re ((T ((T^n) (e 𝕜 j))) i)) at H
  simpa only [q,pow_succ',ContinuousLinearMap.mul_apply] using H

def Stochastic (Q : ℕ → ℕ → ℝ) : Prop :=
  (∀ i j, 0 ≤ Q i j) ∧ (∀ i, Summable (Q i) ∧ ∑' j, Q i j = 1)

/-- State zero is absorbing, natural state i is at i+1. -/
def cemetery (T : C0 𝕜 →L[𝕜] C0 𝕜) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _+1 => 0
  | i+1, 0 => 1 - ∑' j, q T 1 i j
  | i+1, j+1 => q T 1 i j

theorem cemetery_stochastic {T : C0 𝕜 →L[𝕜] C0 𝕜} (hp : Positive T)
    (hc : ‖T‖ ≤ 1) : Stochastic (cemetery T) := by
  constructor
  · intro i j
    cases i <;> cases j
    · norm_num [cemetery]
    · simp [cemetery]
    · exact sub_nonneg.mpr (row_total hp hc _ _)
    · exact q_nonneg hp _ _ _
  · intro i
    cases i with
    | zero =>
      have hs : Summable (cemetery T 0) := (summable_nat_add_iff 1).mp (by
        change Summable (fun n : ℕ => (0:ℝ))
        simp)
      refine ⟨hs, ?_⟩
      rw [hs.tsum_eq_zero_add]
      simp [cemetery]
    | succ i =>
      have hs : Summable (cemetery T (i+1)) := (summable_nat_add_iff 1).mp
        (by simpa [cemetery] using row_summable hp 1 i)
      refine ⟨hs, ?_⟩
      rw [hs.tsum_eq_zero_add]
      simp [cemetery]

def p (Q : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0 => fun i j => if i=j then 1 else 0
  | n+1 => fun i j => ∑' k, Q i k * p Q n k j

theorem cemetery_power {T : C0 𝕜 →L[𝕜] C0 𝕜} (hp : Positive T) (n : ℕ) :
    (∀ j, p (cemetery T) n 0 (j+1) = 0) ∧
    (∀ i j, p (cemetery T) n (i+1) (j+1) = q T n i j) := by
  induction n with
  | zero =>
    constructor
    · simp [p]
    · intro i j
      simp [p,q_zero]
  | succ n ih =>
    constructor
    · intro j
      have E : (fun k => cemetery T 0 k * p (cemetery T) n k (j+1)) = fun _ => 0 := by
        funext k
        cases k <;> simp [cemetery,ih.1]
      simp [p,E]
    · intro i j
      have hs := q_recur hp n i j
      have E : (fun k => cemetery T (i+1) (k+1) * p (cemetery T) n (k+1) (j+1)) =
          fun k => q T 1 i k * q T n k j := by
        funext k
        simp [cemetery,ih.2]
      have hsum : Summable (fun k => cemetery T (i+1) k * p (cemetery T) n k (j+1)) :=
        (summable_nat_add_iff 1).mp (by rw [E]; exact hs.summable)
      change (∑' k, cemetery T (i+1) k * p (cemetery T) n k (j+1)) = _
      rw [hsum.tsum_eq_zero_add,ih.1,mul_zero,zero_add,E,hs.tsum_eq]

end GG
