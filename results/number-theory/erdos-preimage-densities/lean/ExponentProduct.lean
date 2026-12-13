import DensityFinal
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators
namespace ErdosMultiplicity
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

theorem powerful_iff_no_one {d : ℕ} (hd : 0<d) :
    Powerful d ↔ ∀ p, d.factorization p ≠ 1 := by
  constructor
  · rintro ⟨a,b,ha,hb,rfl⟩ p
    have H := Nat.factorization_mul (pow_ne_zero 2 ha.ne') (pow_ne_zero 3 hb.ne')
    rw [Nat.factorization_pow,Nat.factorization_pow] at H
    intro he
    have h := DFunLike.congr_fun H p
    simp only [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul] at h
    omega
  · intro hn
    let A (e : ℕ) := (e-3*(e%2))/2
    let B (e : ℕ) := e%2
    let f := Finsupp.mapRange A (by rfl) d.factorization
    let g := Finsupp.mapRange B (by rfl) d.factorization
    have hf : ∀ p∈f.support, p.Prime := by
      intro p hp
      exact Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp)
    have hg : ∀ p∈g.support, p.Prime := by
      intro p hp
      exact Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp)
    let a := Nat.factorizationEquiv.symm ⟨f,hf⟩
    let b := Nat.factorizationEquiv.symm ⟨g,hg⟩
    have ha : 0<(a:ℕ) := a.2
    have hb : 0<(b:ℕ) := b.2
    have hfa : (a:ℕ).factorization=f := by
      have h := Nat.factorizationEquiv.apply_symm_apply ⟨f,hf⟩
      exact congrArg Subtype.val h
    have hgb : (b:ℕ).factorization=g := by
      have h := Nat.factorizationEquiv.apply_symm_apply ⟨g,hg⟩
      exact congrArg Subtype.val h
    refine ⟨a,b,ha,hb,?_⟩
    apply Nat.factorization_inj hd.ne' (Nat.mul_pos (Nat.pow_pos ha) (Nat.pow_pos hb)).ne'
    rw [Nat.factorization_mul (pow_ne_zero 2 ha.ne') (pow_ne_zero 3 hb.ne'),
      Nat.factorization_pow,Nat.factorization_pow,hfa,hgb]
    ext p
    have h := hn p
    have hh := Nat.mod_lt (d.factorization p) (by decide : 0<2)
    simp only [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul]
    change d.factorization p = 2*A (d.factorization p) + 3*B (d.factorization p)
    dsimp [A,B]
    omega

#print axioms powerful_iff_no_one
end ErdosMultiplicity
