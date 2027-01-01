import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace ASR
open Complex
open scoped ComplexConjugate

def A (z : ℂ) : ℂ := 1+z+z^3+z^7+z^8
def B (z : ℂ) : ℂ := z^2+z^5+z^9+z^10
def C (z : ℂ) : ℂ := z^4+z^6

theorem pow_reduce (z : ℂ) (hz : z^11=1) (k : ℕ) :
    z^(11+k) = z^k := by rw [pow_add,hz,one_mul]

theorem sum_zero (z : ℂ) (hz : z^11=1) (h1 : z≠1) : A z+B z+C z=0 := by
  have h : (A z+B z+C z)*(z-1)=z^11-1 := by unfold A B C; ring
  rw [hz,sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr h1)

theorem conj_root (z : ℂ) (hz : z^11=1) (hn : ‖z‖=1) :
    conj z=z^10 := by
  have h : z*conj z=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]; norm_num
  have h' : z*z^10=1 := by calc
    _ = z^11 := by ring
    _ = 1 := hz
  have h0 : z≠0 := by intro e; simp [e] at hn
  exact mul_left_cancel₀ h0 (h.trans h'.symm)

theorem determinant (z : ℂ) (hz : z^11=1) (hn : ‖z‖=1) :
    A z * conj (B z) - conj (A z) * B z = (z-1)*(z^2+z^8) := by
  have h10 := conj_root z hz hn
  have hA : conj (A z) = 1+z^10+z^8+z^4+z^3 := by
    simp only [A,map_add,map_one,map_pow,h10,← pow_mul]
    rw [show (10*3:ℕ)= (11*2+8) by decide, pow_add, pow_mul, hz]
    -- Remaining powers reduce by multiples of eleven.
    rw [show (10*7:ℕ)= (11*6+4) by decide, pow_add, pow_mul, hz,
        show (10*8:ℕ)= (11*7+3) by decide, pow_add, pow_mul, hz]
    norm_num
  have hB : conj (B z) = z^9+z^6+z^2+z := by
    simp only [B,map_add,map_pow,h10,← pow_mul]
    rw [show (10*2:ℕ)= (11+9) by decide, pow_add, hz,
        show (10*5:ℕ)= (11*4+6) by decide, pow_add, pow_mul, hz,
        show (10*9:ℕ)= (11*8+2) by decide, pow_add, pow_mul, hz,
        show (10*10:ℕ)= (11*9+1) by decide, pow_add, pow_mul, hz]
    norm_num
  rw [hA,hB]
  calc
    _ = (z-1)*(z^2+z^8) + (z^11-1)*(-z^9-z^8-z^7+z^5-z^4-2*z^2-z) := by unfold A B; ring
    _ = _ := by rw [hz,sub_self,zero_mul,add_zero]

theorem determinant_ne (z : ℂ) (hz : z^11=1) (hn : ‖z‖=1) (h1 : z≠1) :
    A z * conj (B z) - conj (A z) * B z ≠ 0 := by
  rw [determinant z hz hn]
  apply mul_ne_zero (sub_ne_zero.mpr h1)
  intro h
  have h0 : z≠0 := by intro e; simp [e] at hn
  have he : z^2*(1+z^6)=0 := by calc
    _ = z^2+z^8 := by ring
    _ = 0 := h
  have h6 : z^6 = -1 := by
    have := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ h0)
    linear_combination this
  have h12 : z^12=1 := by rw [show (12:ℕ)=6*2 by decide,pow_mul,h6]; norm_num
  apply h1
  simpa [pow_succ,hz] using h12

theorem lengths_equal (z : ℂ) (hz : z^11=1) (hn : ‖z‖=1) (h1 : z≠1)
    (a b c : ℝ) (h : (a:ℂ)*A z+(b:ℂ)*B z+(c:ℂ)*C z=0) :
    a=c ∧ b=c := by
  have hs := sum_zero z hz h1
  have he : ((a-c:ℝ):ℂ)*A z+((b-c:ℝ):ℂ)*B z=0 := by
    push_cast
    linear_combination h - (c:ℂ)*hs
  have hc := congrArg conj he
  simp only [map_add,map_mul,Complex.conj_ofReal,map_zero] at hc
  have hd := determinant_ne z hz hn h1
  have ha : ((a-c:ℝ):ℂ)*(A z*conj (B z)-conj (A z)*B z)=0 := by
    linear_combination conj (B z)*he - B z*hc
  have hb : ((b-c:ℝ):ℂ)*(A z*conj (B z)-conj (A z)*B z)=0 := by
    linear_combination A z*hc - conj (A z)*he
  constructor
  · have := (mul_eq_zero.mp ha).resolve_right hd
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp this)
  · have := (mul_eq_zero.mp hb).resolve_right hd
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp this)
end ASR
