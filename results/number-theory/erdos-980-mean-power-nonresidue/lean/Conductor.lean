import Annihilator
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

namespace Erd980

open Finset
open scoped BigOperators

variable {j : ℕ}

def squarefreeProduct (q : Fin j → ℕ) (b : Binary j) : ℕ := ∏ i : Fin j, q i ^ (b i).val

lemma squarefreeProduct_cast (q : Fin j → ℕ) (b : Binary j) :
    (squarefreeProduct q b : ℚ) = primeProduct q (fun i => (b i).val) := by
  simp [squarefreeProduct,primeProduct]

lemma squarefreeProduct_pos {q : Fin j → ℕ} (hq : ∀ i, (q i).Prime) (b : Binary j) :
    0 < squarefreeProduct q b := by
  exact Finset.prod_pos (fun i _ => Nat.pow_pos (hq i).pos)

lemma squarefreeProduct_factorization {q : Fin j → ℕ} (hq : ∀ i, (q i).Prime)
    (hinj : Function.Injective q) (b : Binary j) (i : Fin j) :
    (squarefreeProduct q b).factorization (q i) = (b i).val := by
  have h := primeProduct_valuation hq hinj (fun i => (b i).val) i
  rw [← squarefreeProduct_cast, padicValRat.of_nat, ← Nat.factorization_def _ (hq i)] at h
  exact Int.natCast_inj.mp h

lemma squarefreeProduct_squarefree {q : Fin j → ℕ} (hq : ∀ i, (q i).Prime)
    (hinj : Function.Injective q) (b : Binary j) : Squarefree (squarefreeProduct q b) := by
  classical
  apply (Nat.squarefree_iff_factorization_le_one (squarefreeProduct_pos hq b).ne').mpr
  intro p
  by_cases h : ∃ i, q i = p
  · obtain ⟨i,rfl⟩ := h
    rw [squarefreeProduct_factorization hq hinj]
    have hb := ZMod.val_lt (b i)
    omega
  · unfold squarefreeProduct
    rw [Nat.factorization_prod (fun i _ => pow_ne_zero _ (hq i).ne_zero)]
    simp only [Finsupp.finsetSum_apply]
    have hz : (∑ i : Fin j, (q i ^ (b i).val).factorization p) = 0 := by
      apply sum_eq_zero
      intro i _
      rw [Nat.Prime.factorization_pow (hq i)]
      exact Finsupp.single_eq_of_ne (fun he => h ⟨i,he.symm⟩)
    rw [hz]
    omega

/-- Positive fundamental discriminant, including D(1)=1. -/
def discr (m : ℕ) : ℕ := if m % 4 = 1 then m else 4*m

lemma divides_discr (m : ℕ) : m ∣ discr m := by unfold discr; split <;> simp

/-- Primitive quadratic character of positive fundamental discriminant D on coprime
positive a. For odd D (necessarily 1 mod4) reciprocity gives J(a|D), and for even D
an allowed a is odd, giving J(D|a). Thus this handles even a as well. -/
def quadChar (D a : ℕ) : ℤ := if D % 2 = 1 then jacobiSym a D else jacobiSym D a

/-- The actual M-cyclotomic subfield of C. -/
noncomputable def cyclo (ζ : ℂ) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζ}

lemma cyclo_root_mem (ζ : ℂ) : ζ ∈ cyclo ζ := IntermediateField.subset_adjoin ℚ {ζ} (by simp)

/-- Classical conductor theorem for a positive squarefree integer (quadratic
subfields of a cyclotomic field); this is independent of the selected prime pattern. -/
def QuadraticConductorPrior : Prop := ∀ M : ℕ, 0 < M → ∀ ζ : ℂ, IsPrimitiveRoot ζ M →
  ∀ m : ℕ, 0 < m → Squarefree m →
    (positiveRoot (m:ℚ) 2 ∈ cyclo ζ ↔ discr m ∣ M)

lemma conductor_space_iff (hC : QuadraticConductorPrior) {M : ℕ} (hM : 0 < M) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ M) {q : Fin j → ℕ} (hq : ∀ i,(q i).Prime) (hinj : Function.Injective q)
    (b : Binary j) : b ∈ squareSpace (cyclo ζ) hq ↔ discr (squarefreeProduct q b) ∣ M := by
  rw [mem_squareSpace,BinaryRelation,← squarefreeProduct_cast]
  exact hC M hM ζ hζ _ (squarefreeProduct_pos hq b) (squarefreeProduct_squarefree hq hinj b)

lemma binary_support_divisor (hC : QuadraticConductorPrior) {M : ℕ} (hM : 0 < M) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ M) {q : Fin j → ℕ} (hq : ∀ i,(q i).Prime) (hinj : Function.Injective q)
    (b : squareSpace (cyclo ζ) hq) (i : Fin j) (h : ¬ q i ∣ M) : b.val i = 0 := by
  by_contra hn
  have hval : (b.val i).val = 1 := by
    rcases binary_eq_zero_or_one (b.val i) with he|he
    · exact False.elim (hn he)
    · simp [he,ZMod.val_one]
  have hdvd : q i ∣ squarefreeProduct q b.val := by
    unfold squarefreeProduct
    apply dvd_trans _ (Finset.dvd_prod_of_mem _ (mem_univ i))
    simp [hval]
  exact h (hdvd.trans ((divides_discr _).trans ((conductor_space_iff hC hM hζ hq hinj _).mp b.property)))

end Erd980
