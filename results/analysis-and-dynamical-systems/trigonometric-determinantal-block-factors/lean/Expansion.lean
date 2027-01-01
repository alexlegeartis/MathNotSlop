module
public import ToeplitzGram
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
open scoped Matrix ComplexConjugate BigOperators
open Matrix Finset Equiv
namespace TDBF
variable {m : ℕ}

noncomputable def offEntry (r : Fin m→ℂ) (i j : Fin m) (N : ℕ) : ℂ :=
 (1-(conj (r i)*r j)^(m+N))/(1-conj (r i)*r j)

theorem det_term (r : Fin m→ℂ) (hu : ∀ i,conj (r i)*r i=1) (hinj : Function.Injective r)
    (N : ℕ) (σ : Perm (Fin m)) :
    (∏ i,gram r N (σ i) i) =
    ((m+N:ℕ):ℂ)^(m-σ.support.card) * ∏ i∈σ.support,offEntry r (σ i) i N := by
  classical
  have hh : ∀ i∈σ.support, gram r N (σ i) i=offEntry r (σ i) i N := by
    intro i hi
    exact gram_offdiag r hu hinj N (Equiv.Perm.mem_support.mp hi)
  have hc : ∀ i∈(univ : Finset (Fin m))\σ.support, gram r N (σ i) i=(m+N:ℕ) := by
    intro i hi
    have hg : σ i=i := by simpa [Equiv.Perm.mem_support] using (mem_sdiff.mp hi).2
    rw [hg,gram_diag r hu]
  rw [←Finset.prod_sdiff (subset_univ σ.support),Finset.prod_congr rfl hc,Finset.prod_const]
  rw [Finset.card_sdiff_of_subset (subset_univ _),Finset.card_univ,Fintype.card_fin]
  rw [Finset.prod_congr rfl hh]

theorem determinant_expansion (r : Fin m→ℂ) (hu : ∀ i,conj (r i)*r i=1)
    (hinj : Function.Injective r) (N : ℕ) :
    (gram r N).det =
      ∑ σ : Perm (Fin m), (Equiv.Perm.sign σ : ℂ) *
        (((m+N:ℕ):ℂ)^(m-σ.support.card) * ∏ i∈σ.support,offEntry r (σ i) i N) := by
  classical
  rw [det_apply']
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [det_term r hu hinj]

theorem swap_support (a b : Fin m) (hne : a≠b) :
    (Equiv.swap a b).support={a,b} := Equiv.Perm.support_swap hne

theorem swap_term (r : Fin m→ℂ) (N : ℕ) {a b : Fin m} (hne : a≠b) :
    (Equiv.Perm.sign (Equiv.swap a b) : ℂ) *
       (((m+N:ℕ):ℂ)^(m-(Equiv.swap a b).support.card) *
         ∏ i∈(Equiv.swap a b).support,offEntry r ((Equiv.swap a b) i) i N)
      = -((m+N:ℕ):ℂ)^(m-2)*offEntry r b a N*offEntry r a b N := by
  classical
  rw [swap_support a b hne,Finset.card_pair hne,Equiv.Perm.sign_swap hne,
    Finset.prod_insert (by simpa using hne),Finset.prod_singleton]
  simp
  ring

theorem fixed_or_swap_or_at_least_three (σ : Perm (Fin m)) :
    σ=1 ∨ σ.IsSwap ∨ 3≤σ.support.card := by
  classical
  by_cases h : σ=1
  · exact Or.inl h
  · right
    have hh : 2≤σ.support.card := Equiv.Perm.two_le_card_support_of_ne_one h
    by_cases h2 : σ.support.card=2
    · exact Or.inl (Equiv.Perm.card_support_eq_two.mp h2)
    · exact Or.inr (by omega)

#print axioms TDBF.determinant_expansion
#print axioms TDBF.swap_term
end TDBF
