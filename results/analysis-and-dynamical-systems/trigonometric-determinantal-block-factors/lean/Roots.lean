module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
open scoped ComplexConjugate
namespace TDBF
noncomputable def u : ℂ := ⟨3,4⟩
noncomputable def v : ℂ := ⟨3,-4⟩
noncomputable def w : ℂ := u/5
noncomputable def wbar : ℂ := v/5
theorem uv_sum : u+v=6 := by apply Complex.ext <;> norm_num [u,v]
theorem uv_prod : u*v=25 := by apply Complex.ext <;> norm_num [u,v,Complex.mul_re,Complex.mul_im]
theorem wbar_conj : wbar=conj w := by
  rw [wbar,w,map_div₀]; congr 1; apply Complex.ext <;> norm_num [u,v]
theorem w_prod : w*wbar=1 := by
  unfold w wbar
  rw [div_mul_div_comm,uv_prod]
  norm_num
theorem w_sum : w+wbar=6/5 := by rw [w,wbar,←add_div,uv_sum]
theorem w_norm : ‖w‖=1 := by
  have hh : Complex.normSq w=1 := by
    rw [w,Complex.normSq_div]
    norm_num [u,Complex.normSq]
  have hn := Complex.sq_norm w
  rw [hh] at hn
  nlinarith [norm_nonneg w]

def traceZ : ℕ→ℤ
  | 0 => 2
  | 1 => 6
  | n+2 => 6*traceZ (n+1)-25*traceZ n

theorem traceZ_complex : ∀ n : ℕ, (traceZ n : ℂ)=u^n+v^n
  | 0 => by simp [traceZ]; norm_num
  | 1 => by simp [traceZ,uv_sum]
  | n+2 => by
    simp only [traceZ,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    rw [traceZ_complex (n+1),traceZ_complex n]
    rw [←uv_sum,←uv_prod]
    simp only [pow_succ]
    ring

theorem traceZ_mod : ∀ n : ℕ, (traceZ (n+1)) % 5=1
  | 0 => by decide
  | n+1 => by
    have hh := traceZ_mod n
    change (6*traceZ (n+1)-25*traceZ n)%5=1
    omega

theorem w_infinite_order (n : ℕ) (hn : 0<n) : w^n≠1 := by
  intro he
  have hv : wbar^n=1 := by
    have hh := congrArg (fun z : ℂ=>z^n) w_prod
    rw [mul_pow,one_pow,he,one_mul] at hh
    exact hh
  have hu : u^n=(5:ℂ)^n := by
    rw [w,div_pow,div_eq_iff (pow_ne_zero _ (by norm_num : (5:ℂ)≠0)),one_mul] at he
    exact he
  have hv' : v^n=(5:ℂ)^n := by
    rw [wbar,div_pow,div_eq_iff (pow_ne_zero _ (by norm_num : (5:ℂ)≠0)),one_mul] at hv
    exact hv
  have hz : (traceZ n : ℂ)=(2*5^n:ℤ) := by
    rw [traceZ_complex,hu,hv']
    push_cast
    ring
  have hz' : traceZ n=2*5^n := Int.cast_inj.mp hz
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hc := traceZ_mod k
  rw [hz',pow_succ] at hc
  omega

theorem xi_infinite_order (s n : ℕ) (hs : 0<s) (hn : 0<n) :
    ((w^2)^s)^n≠1 := by
  rw [←pow_mul,←pow_mul]
  exact w_infinite_order _ (Nat.mul_pos (by decide : 0<2) (Nat.mul_pos hs hn))
end TDBF
