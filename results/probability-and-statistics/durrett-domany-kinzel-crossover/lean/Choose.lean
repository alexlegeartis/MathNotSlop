import IID
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace DK
open Real
lemma choice_window {ε : ℝ} (he : 0<ε) (hsmall : ε ≤ 1/(80000:ℝ)^2) :
    ∃ (p : Params) (H : ℕ), 1 ≤ H ∧ p.ε = ε ∧ p.d = 1/(16*(H:ℝ)) ∧
      100000000 ≤ p.ε*(16*(H:ℝ))^2 ∧
      √ε / 160000 ≤ (1-ε)*(1+p.d)/2 - 1/2 ∧ (1-ε)*(1+p.d)/2 ≤ 1-ε := by
  let x := √ε
  have hx : 0 < x := Real.sqrt_pos.mpr he
  have xx : x^2=ε := Real.sq_sqrt he.le
  have xt : x ≤ 1/80000 := by nlinarith
  let H := ⌈10000/(16*x)⌉₊
  have l : 10000 ≤ (H:ℝ)*(16*x) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have u : (H:ℝ) < 10000/(16*x)+1 := Nat.ceil_lt_add_one (by positivity)
  have k := (lt_div_iff₀ (by positivity : 0<16*x)).mp (show (H:ℝ)-1 < 10000/(16*x) by linarith)
  have hpos : 0 < (H:ℝ) := pos_of_mul_pos_left (by linarith : (0:ℝ)<H*(16*x)) (by positivity)
  have hn : 1 ≤ H := by
    have h : 0 < H := by exact_mod_cast hpos
    omega
  have h1 : (1:ℝ) ≤ H := by exact_mod_cast hn
  let N : ℝ := 16*(H:ℝ)
  have np : 0<N := by unfold N; positivity
  have nl : 10000 ≤ N*x := by unfold N; linarith
  have nu : N*x ≤ 20000 := by unfold N; linarith
  have eh : ε < 1/2 := by linarith
  have dh : 1/N ≤ 1/2 := by rw [div_le_div_iff₀ np (by norm_num)]; unfold N; linarith
  let p : Params := ⟨1/N,ε,by positivity,dh,he,by linarith⟩
  refine ⟨p,H,hn,rfl,rfl,?_,?_,?_⟩
  · change 100000000 ≤ ε*N^2
    rw [← xx]
    nlinarith only [sq_nonneg (N*x-10000),nl]
  · have u1 : x/40000 ≤ (1-ε)/N := by
      rw [div_le_div_iff₀ (by norm_num) np]; linarith
    have u2 : ε ≤ x/80000 := by nlinarith
    change x / 160000 ≤ (1-ε)*(1+1/N)/2 - 1/2
    rw [mul_add,mul_one,← mul_div_assoc,mul_one]
    linarith
  · change (1-ε)*(1+1/N)/2 ≤ 1-ε
    nlinarith [mul_le_mul_of_nonneg_left dh (show 0≤1-ε by linarith)]
end DK
