import Fourier
import Mathlib.Data.Nat.Choose.Sum
open Finset Complex
namespace CrootLev
noncomputable section

/-- Number of negative signs in a binary vector, with high bit the last sign. -/
def negCount : ℕ→ℕ→ℕ
  | 0,_=>0
  | n+1,k=>if k<2^n then negCount n k else negCount n (k-2^n)+1

def parity (n k : ℕ) : ℝ := (-1)^negCount n k

def signSum (n k : ℕ) : ℝ := n-2*(negCount n k:ℝ)

theorem negCount_low {n k : ℕ} (hk : k<2^n) : negCount (n+1) k=negCount n k := by
  simp [negCount,hk]

theorem negCount_high (n k : ℕ) : negCount (n+1) (2^n+k)=negCount n k+1 := by
  simp [negCount, show ¬2^n+k<2^n by omega]

theorem parity_low {n k : ℕ} (hk : k<2^n) : parity (n+1) k=parity n k := by
  simp [parity,negCount_low hk]

theorem parity_high (n k : ℕ) : parity (n+1) (2^n+k)= -parity n k := by
  simp [parity,negCount_high,pow_succ]

theorem parity_abs (n k : ℕ) : |parity n k|=1 := by simp [parity,abs_pow]

theorem negCount_le (n : ℕ) (k : ℕ) : negCount n k≤n := by
  induction n generalizing k with
  | zero=>simp [negCount]
  | succ n ih=>
    unfold negCount
    split_ifs
    · exact (ih k).trans (Nat.le_succ n)
    · exact Nat.succ_le_succ (ih _)

theorem signSum_bound (n k : ℕ) : |signSum n k|≤n := by
  unfold signSum
  rw [abs_le]
  have H : (negCount n k:ℝ)≤n := by exact_mod_cast negCount_le n k
  have J : 0≤(negCount n k:ℝ):=by positivity
  constructor <;> linarith

/-- Exact factorization of the finite Thue–Morse exponential sum. -/
def dyadicPoly (n : ℕ) (w : ℂ) : ℂ := ∑ k∈range (2^n),(parity n k:ℂ)*w^k

theorem dyadicPoly_succ (n : ℕ) (w : ℂ) : dyadicPoly (n+1) w=dyadicPoly n w*(1-w^(2^n)) := by
  unfold dyadicPoly
  rw [pow_succ, mul_two, sum_range_add]
  have H : (∑ k∈range (2^n), (parity (n+1) k:ℂ)*w^k)=∑ k∈range (2^n),(parity n k:ℂ)*w^k := by
    apply sum_congr rfl
    intro k hk
    rw [parity_low (mem_range.mp hk)]
  rw [H]
  have J : (∑ k∈range (2^n),(parity (n+1) (2^n+k):ℂ)*w^(2^n+k)) =
      -(∑ k∈range (2^n),(parity n k:ℂ)*w^k)*w^(2^n) := by
    rw [←sum_neg_distrib,sum_mul]
    apply sum_congr rfl
    intro k hk
    rw [parity_high,Complex.ofReal_neg,pow_add]
    ring
  rw [J]
  ring

theorem norm_pair (w : ℂ) (hw : ‖w‖=1) : ‖(1-w)*(1-w^2)‖≤16/5 := by
  have hnormSq : Complex.normSq w=1 := by rw [←Complex.sq_norm,hw]; norm_num
  have H : ‖1-w‖^2+‖1+w‖^2=4:=by
    rw [Complex.sq_norm,Complex.sq_norm]
    simp [Complex.normSq_apply] at hnormSq ⊢
    nlinarith
  let A:=‖1-w‖^2
  have hA : 0≤A:=sq_nonneg _
  have hA1 : A≤4:=by dsimp [A]; nlinarith [sq_nonneg ‖1+w‖]
  have hp : 0≤(A-8/3)^2*(A+4/3):=mul_nonneg (sq_nonneg _) (by linarith)
  have hpoly : A^2*(4-A)≤256/27 := by nlinarith
  have he : ‖(1-w)*(1-w^2)‖^2=A^2*(4-A) := by
    rw [show 1-w^2=(1-w)*(1+w) by ring,norm_mul,norm_mul]
    dsimp [A]
    nlinarith [congrArg (fun r : ℝ=>r*‖1-w‖^4) H]
  have hsq : ‖(1-w)*(1-w^2)‖^2≤(16/5:ℝ)^2:=by rw [he]; linarith
  nlinarith [norm_nonneg ((1-w)*(1-w^2))]

theorem dyadicPoly_even_bound (m : ℕ) (w : ℂ) (hw : ‖w‖=1) :
  ‖dyadicPoly (2*m) w‖≤(16/5:ℝ)^m := by
  induction m with
  | zero=>simp [dyadicPoly,parity,negCount]
  | succ m ih=>
    rw [show 2*(m+1)=2*m+1+1 by omega,dyadicPoly_succ,dyadicPoly_succ,mul_assoc]
    have hexp : w^((2:ℕ)^(2*m+1))=(w^((2:ℕ)^(2*m)))^2:=by
      rw [←pow_mul,pow_succ]
    rw [hexp,norm_mul,pow_succ]
    have hwp : ‖w^(2^(2*m):ℕ)‖=1 := by rw [norm_pow,hw,one_pow]
    have hp := norm_pair (w^(2^(2*m):ℕ)) hwp
    exact mul_le_mul ih hp (norm_nonneg _) (pow_nonneg (by norm_num : (0:ℝ)≤16/5) _)

/-- Explicit exact polynomial bound normalized by the number of sign vectors. -/
theorem dyadicPoly_normalized (m : ℕ) (w : ℂ) (hw : ‖w‖=1) :
  ‖dyadicPoly (2*m) w‖/(2:ℝ)^(2*m)≤(4/5:ℝ)^m := by
  apply (div_le_iff₀ (by positivity)).mpr
  have H:=dyadicPoly_even_bound m w hw
  have E : (4/5:ℝ)^m*2^(2*m)=(16/5:ℝ)^m := by
    rw [pow_mul,←mul_pow]
    norm_num
  rwa [E]

end
end CrootLev
