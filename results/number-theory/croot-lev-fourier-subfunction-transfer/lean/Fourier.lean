import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open Finset Complex
namespace CrootLev
noncomputable section

variable {p : ℕ} [NeZero p]

def root (p : ℕ) : ℂ := Complex.exp (2*Real.pi*I/p)

theorem root_primitive (p : ℕ) [NeZero p] : IsPrimitiveRoot (root p) p :=
  Complex.isPrimitiveRoot_exp p (NeZero.ne p)

theorem root_norm (p : ℕ) : ‖root p‖=1 := by
  unfold root
  convert Complex.norm_exp_ofReal_mul_I (2*Real.pi/(p:ℝ)) using 1
  push_cast; ring

def char (x : ZMod p) : ℂ := root p ^ x.val

theorem char_zero : char (0:ZMod p)=1 := by simp [char]

theorem char_add (x y : ZMod p) : char (x+y)=char x*char y := by
  rw [char,char,char,ZMod.val_add,←pow_eq_pow_mod _ (root_primitive p).pow_eq_one,pow_add]

theorem char_natCast (j : ℕ) : char (j:ZMod p)=root p^j := by
  rw [char,ZMod.val_natCast,←pow_eq_pow_mod _ (root_primitive p).pow_eq_one]

theorem char_norm (x : ZMod p) : ‖char x‖=1 := by simp [char,root_norm]

theorem char_eq_one_iff (x : ZMod p) : char x=1 ↔ x=0 := by
  rw [char,(root_primitive p).pow_eq_one_iff_dvd]
  constructor
  · intro hx
    have H:=Nat.eq_zero_of_dvd_of_lt hx x.val_lt
    have Hx:=ZMod.natCast_zmod_val x
    rw [H,Nat.cast_zero] at Hx
    exact Hx.symm
  · rintro rfl; simp

def additiveChar : AddChar (ZMod p) ℂ := ⟨char,char_zero,char_add⟩

theorem orthogonality (t : ZMod p) : ∑ x:ZMod p,char (t*x)=if t=0 then (p:ℂ) else 0 := by
  by_cases ht : t=0
  · simp [ht,char_zero,ZMod.card]
  · rw [if_neg ht]
    let ψ : AddChar (ZMod p) ℂ := ⟨fun x=>char (t*x), by simp [char_zero],by
      intro x y; rw [mul_add,char_add]⟩
    have hψ : ψ≠1 := by
      intro h
      have H : ψ 1=1 := by rw [h]; simp
      change char (t*1)=1 at H
      rw [mul_one,char_eq_one_iff] at H
      exact ht H
    exact AddChar.sum_eq_zero_of_ne_one hψ

/-- The arithmetic average of a real function on the literal cyclic group. -/
def avg (f : ZMod p→ℝ) : ℝ := (p:ℝ)⁻¹ * ∑ x,f x

def avgC (f : ZMod p→ℂ) : ℂ := (p:ℂ)⁻¹ * ∑ x,f x

/-- The positive-exponent normalized Fourier transform used in Problem 7.7. -/
def hat (f : ZMod p→ℝ) (z : ZMod p) : ℂ := avgC (fun x=>(f x:ℂ)*char (z*x))

theorem avg_const (c : ℝ) : avg (fun _ : ZMod p=>c)=c := by
  simp [avg,ZMod.card,←mul_assoc,NeZero.ne p]

theorem avg_add (f g : ZMod p→ℝ) : avg (fun x=>f x+g x)=avg f+avg g := by
  simp [avg,sum_add_distrib,mul_add]

theorem avg_sub (f g : ZMod p→ℝ) : avg (fun x=>f x-g x)=avg f-avg g := by
  simp [avg,sum_sub_distrib,mul_sub]

theorem avg_mul (c : ℝ) (f : ZMod p→ℝ) : avg (fun x=>c*f x)=c*avg f := by
  rw [avg,←mul_sum,mul_left_comm]; rfl

theorem avg_mono {f g : ZMod p→ℝ} (h : ∀ x,f x≤g x) : avg f≤avg g := by
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _=>h x) (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem avg_nonneg {f : ZMod p→ℝ} (h : ∀ x,0≤f x) : 0≤avg f := by
  simpa [avg_const] using avg_mono (f:=fun _=>0) h

theorem hat_zero (f : ZMod p→ℝ) : hat f 0=(avg f:ℂ) := by
  simp [hat,avgC,avg,char_zero,Complex.ofReal_sum]

theorem hat_sub (f g : ZMod p→ℝ) (z : ZMod p) : hat (fun x=>f x-g x) z=hat f z-hat g z := by
  simp [hat,avgC,sub_mul,sum_sub_distrib,mul_sub]

theorem hat_const (c : ℝ) (z : ZMod p) (hz : z≠0) : hat (fun _=>c) z=0 := by
  simp [hat,avgC,←mul_sum,orthogonality,hz]

theorem hat_scale (c : ℝ) (f : ZMod p→ℝ) (z : ZMod p) :
  hat (fun x=>c*f x) z=(c:ℂ)*hat f z := by
  simp only [hat,avgC,Complex.ofReal_mul,mul_assoc,←mul_sum]
  ring

theorem hat_formula (f : ZMod p→ℝ) (z : ZMod p) :
  hat f z=(p:ℂ)⁻¹*∑ x,(f x:ℂ)*Complex.exp (2*Real.pi*I*(z.val*x.val)/p) := by
  unfold hat avgC
  congr 1
  apply sum_congr rfl
  intro x hx
  change (f x:ℂ)*root p^(z*x).val=(f x:ℂ)*Complex.exp (2*Real.pi*I*(z.val*x.val)/p)
  rw [ZMod.val_mul,←pow_eq_pow_mod _ (root_primitive p).pow_eq_one,root,←Complex.exp_nat_mul]
  push_cast
  congr 2
  ring

/-- Exact bilinear Fourier pairing, including the zero coefficient. -/
theorem pairing (f t : ZMod p→ℝ) :
  (avg (fun x=>f x*t x):ℂ)=∑ z:ZMod p,hat f z*hat t (-z) := by
  symm
  simp only [hat,avgC,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum,avg]
  calc
    _ = (p:ℂ)⁻¹*(p:ℂ)⁻¹*∑ z:ZMod p,
        (∑ x:ZMod p,(f x:ℂ)*char (z*x))*(∑ y:ZMod p,(t y:ℂ)*char (-z*y)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro z hz
      ring
    _ = (p:ℂ)⁻¹*(p:ℂ)⁻¹*∑ z:ZMod p,∑ x:ZMod p,∑ y:ZMod p,
        ((f x:ℂ)*(t y:ℂ))*char (z*(x-y)) := by
      congr 1
      apply sum_congr rfl
      intro z hz
      rw [sum_mul]
      apply sum_congr rfl
      intro x hx
      rw [mul_sum]
      apply sum_congr rfl
      intro y hy
      rw [mul_sub,sub_eq_add_neg,←neg_mul,char_add]
      ring
    _ = (p:ℂ)⁻¹*(p:ℂ)⁻¹*∑ x:ZMod p,∑ y:ZMod p,
        ((f x:ℂ)*(t y:ℂ))*∑ z:ZMod p,char ((x-y)*z) := by
      congr 1
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      rw [sum_comm]
      apply sum_congr rfl
      intro y hy
      rw [mul_sum]
      apply sum_congr rfl
      intro z hz
      rw [mul_comm z]
    _ = (p:ℂ)⁻¹*∑ x:ZMod p,(f x:ℂ)*(t x:ℂ) := by
      simp_rw [orthogonality,sub_eq_zero,mul_ite,mul_zero]
      simp only [sum_ite_eq,mem_univ,ite_true,←sum_mul]
      have hp : (p:ℂ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne p)
      field_simp
      <;> ring

end
end CrootLev
