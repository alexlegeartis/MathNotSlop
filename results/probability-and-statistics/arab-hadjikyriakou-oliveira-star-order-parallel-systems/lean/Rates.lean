import Base
import Mathlib.Algebra.BigOperators.Fin
open Finset
namespace ExpStar
noncomputable section
def thetaR (k : ℕ) (T : ℝ) (i : Fin (k+1)) := T^(2*(i.val+1))
def excessR (k : ℕ) (T : ℝ) (r : ℕ → ℝ) :=
  ∑ i : Fin k, (r i.val - 1) * thetaR k T i.castSucc
def lamR (k : ℕ) (T : ℝ) (r : ℕ → ℝ) (i : Fin (k+1)) :=
  if i.val < k then r i.val * thetaR k T i else thetaR k T i - excessR k T r
variable {k : ℕ} {T : ℝ} {r : ℕ → ℝ}
lemma excess_bounds (hT : 128*((k:ℝ)+1) ≤ T) (hr : ∀ i < k, 2 ≤ r i ∧ r i ≤ 32) :
    0 ≤ excessR k T r ∧ excessR k T r ≤ thetaR k T (Fin.last k)/2 := by
  have ht : 1 ≤ T := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have ht0 : 0 < T := by linarith
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (by linarith [(hr i i.isLt).1])
      (pow_nonneg ht0.le _)
  calc
    _ ≤ ∑ _i : Fin k, 31 * T^(2*k) := by
      apply sum_le_sum
      intro i _
      exact mul_le_mul (by linarith [(hr i i.isLt).2])
        (pow_le_pow_right₀ ht (by simp only [Fin.val_castSucc]; omega))
        (pow_nonneg ht0.le _) (by norm_num)
    _ = (k:ℝ) * (31*T^(2*k)) := by simp
    _ ≤ thetaR k T (Fin.last k)/2 := by
      have h : (k:ℝ)*31 ≤ T^2/2 := by nlinarith
      have g := mul_le_mul_of_nonneg_right h (pow_nonneg ht0.le (2*k))
      unfold thetaR
      rw [Fin.val_last, show 2*(k+1)=2*k+2 by omega, pow_add]
      linarith only [g]
lemma theta_jump (hT : 128*((k:ℝ)+1) ≤ T) {i j : Fin (k+1)} (h : i < j) :
    32 * thetaR k T i < thetaR k T j / 2 := by
  have ht : 128 ≤ T := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have ht0 : 0 < T := by linarith
  have H := mul_lt_mul_of_pos_left (show (64:ℝ) < T^2 by nlinarith)
    (pow_pos ht0 (2*(i.val+1)))
  have he : T^(2*(i.val+1)+2) ≤ T^(2*(j.val+1)) :=
    pow_le_pow_right₀ (by linarith : 1 ≤ T) (by omega)
  rw [pow_add] at he
  unfold thetaR
  linarith only [H,he]
lemma rates_ok (hT : 128*((k:ℝ)+1) ≤ T) (hr : ∀ i < k, 2 ≤ r i ∧ r i ≤ 32) :
    PositiveRates (thetaR k T) ∧ PositiveRates (lamR k T r) ∧
    (∀ i, thetaR k T i / 2 ≤ lamR k T r i ∧ lamR k T r i ≤ 32 * thetaR k T i) ∧
    StrictMajorized (lamR k T r) (thetaR k T) := by
  have ht : 0 < T := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hp : PositiveRates (thetaR k T) := fun _ => pow_pos ht _
  have g := excess_bounds hT hr
  have bd (i : Fin (k+1)) : thetaR k T i / 2 ≤ lamR k T r i ∧
      lamR k T r i ≤ 32 * thetaR k T i := by
    unfold lamR
    split
    · rename_i h; constructor <;> nlinarith [(hr _ h).1,(hr _ h).2,hp i]
    · rename_i h
      have e : i = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
      subst i
      constructor <;> linarith [hp (Fin.last k),g.1,g.2]
  refine ⟨hp, fun i => lt_of_lt_of_le (half_pos (hp i)) (bd i).1, bd, ?_, ?_, ?_, ?_⟩
  · intro i j h
    exact (bd i).2.trans_lt ((theta_jump hT h).trans_le (bd j).1)
  · intro i j h
    linarith [theta_jump hT h,hp i,hp j]
  · rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
    simp only [lamR, Fin.val_castSucc, Fin.isLt, if_true, Fin.val_last, lt_self_iff_false,
      if_false, excessR, sub_mul, one_mul, sum_sub_distrib]
    ring
  · intro j hj hjk
    apply sum_lt_sum_of_nonempty
    · exact ⟨0,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    · intro i hi
      have hij := (mem_filter.mp hi).2
      have hik : i.val < k := by omega
      rw [lamR, if_pos hik]
      nlinarith [hp i,(hr _ hik).1]

lemma rates_integral (T : ℕ) (r : ℕ → ℕ) (hT : 128*((k:ℝ)+1) ≤ (T:ℝ))
    (hr : ∀ i < k, 2 ≤ (r i : ℝ) ∧ (r i : ℝ) ≤ 32) (i : Fin (k+1)) :
    ∃ m : ℕ, lamR k T (fun j => (r j : ℝ)) i = (m:ℝ) := by
  have hp := (rates_ok hT (r := fun j => (r j : ℝ)) hr).2.1 i
  let z : ℤ := if i.val < k then (r i.val : ℤ) * (T:ℤ)^(2*(i.val+1))
    else (T:ℤ)^(2*(i.val+1)) - ∑ j : Fin k, ((r j.val:ℤ)-1)*(T:ℤ)^(2*(j.val+1))
  have he : lamR k T (fun j => (r j : ℝ)) i = (z:ℝ) := by
    unfold lamR z excessR thetaR
    split <;> simp
  rw [he] at hp
  have hz : (0:ℤ) < z := by exact_mod_cast hp
  have H:(z.toNat:ℤ)=z:=Int.toNat_of_nonneg hz.le
  exact ⟨z.toNat,by rw [he]; exact_mod_cast H.symm⟩
end
end ExpStar
