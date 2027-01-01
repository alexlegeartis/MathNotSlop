module
public import Roots
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.FinCases

@[expose] public section
open scoped ComplexConjugate BigOperators
open Polynomial
namespace TDBF

noncomputable def ζ (k : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / k)
theorem ζ_root {k : ℕ} (hk : k≠0) : IsPrimitiveRoot (ζ k) k := Complex.isPrimitiveRoot_exp k hk

theorem wbar_infinite_order (n : ℕ) (hn : 0<n) : wbar^n≠1 := by
  intro he
  have hh := congrArg (fun z : ℂ=>z^n) w_prod
  rw [mul_pow,one_pow,he,mul_one] at hh
  exact w_infinite_order n hn hh

theorem w_ne_wbar : w≠wbar := by
  intro he
  exact w_infinite_order 2 (by decide) (by simpa [pow_two,←he] using w_prod)

abbrev RootIdx (k : ℕ) := Fin 2 ⊕ Fin k
noncomputable def roots (k : ℕ) : RootIdx k→ℂ
  | .inl i => if i=0 then w else wbar
  | .inr j => ζ k ^ j.val

theorem ζ_pow_root {k : ℕ} (hk : k≠0) (j : ℕ) : (ζ k ^ j)^k=1 := by
  rw [←pow_mul,Nat.mul_comm,pow_mul,(ζ_root hk).pow_eq_one,one_pow]

theorem roots_unit (k : ℕ) (i : RootIdx k) : ‖roots k i‖=1 := by
  cases i with
  | inl i =>
    by_cases h : i=0
    · simp [roots,h,w_norm]
    · simp [roots,h,wbar_conj,w_norm]
  | inr j =>
    have hk : k≠0 := Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)
    exact Complex.norm_eq_one_of_pow_eq_one (ζ_pow_root hk j.val) hk

theorem roots_inj (k : ℕ) : Function.Injective (roots k) := by
  intro i j h
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      fin_cases a <;> fin_cases b <;> simp [roots,w_ne_wbar,w_ne_wbar.symm] at h ⊢
    | inr b =>
      have hk : 0<k := Nat.zero_lt_of_lt b.isLt
      have hh := congrArg (fun z : ℂ=>z^k) h
      by_cases ha : a=0
      · simp [roots,ha,ζ_pow_root hk.ne'] at hh
        exact False.elim (w_infinite_order k hk hh)
      · simp [roots,ha,ζ_pow_root hk.ne'] at hh
        exact False.elim (wbar_infinite_order k hk hh)
  | inr a =>
    cases j with
    | inl b =>
      have hk : 0<k := Nat.zero_lt_of_lt a.isLt
      have hh := congrArg (fun z : ℂ=>z^k) h.symm
      by_cases hb : b=0
      · simp [roots,hb,ζ_pow_root hk.ne'] at hh
        exact False.elim (w_infinite_order k hk hh)
      · simp [roots,hb,ζ_pow_root hk.ne'] at hh
        exact False.elim (wbar_infinite_order k hk hh)
    | inr b =>
      have hk : k≠0 := Nat.ne_of_gt (Nat.zero_lt_of_lt a.isLt)
      exact congrArg Sum.inr (Fin.ext ((ζ_root hk).pow_inj a.isLt b.isLt h))

noncomputable def p2 : ℝ[X] := X^2-C (6/5)*X+1
noncomputable def pR (k : ℕ) : ℝ[X] :=
  if k=0 then p2 else p2*(X^k-1)

noncomputable def p (k : ℕ) : ℂ[X] := (pR k).map (algebraMap ℝ ℂ)

end TDBF
