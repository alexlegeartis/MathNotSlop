module
public import Frequencies
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section
open scoped Matrix ComplexConjugate BigOperators
open Matrix Polynomial Finset Equiv
namespace TDBF
abbrev LC := LaurentPolynomial ℂ
noncomputable def η (k : ℕ) (i j : Fin (2+k)) : ℂ := conj (rFin k i)*rFin k j
noncomputable def A (k : ℕ) (i j : Fin (2+k)) : ℂ := (1-η k i j)⁻¹
noncomputable def B (k : ℕ) (i j : Fin (2+k)) : ℂ := (η k i j)^(2+k)/(1-η k i j)
noncomputable def offP (k : ℕ) (i j : Fin (2+k)) : LC :=
  AddMonoidAlgebra.single 0 (A k i j) -
    AddMonoidAlgebra.single (tag k j-tag k i) (B k i j)
noncomputable def coeffP (k : ℕ) (σ : Perm (Fin (2+k))) : LC :=
  (Equiv.Perm.sign σ : LC) * ∏ i∈σ.support,offP k (σ i) i
noncomputable def signal (k : ℕ) : LC[X] :=
  ∑ σ : Perm (Fin (2+k)), C (coeffP k σ) * X^((2+k)-σ.support.card)

theorem η_ne_one (k : ℕ) {i j : Fin (2+k)} (hne : i≠j) : η k i j≠1 := ratio_nonone k hne

theorem A_ne_zero (k : ℕ) {i j : Fin (2+k)} (hne : i≠j) :
    A k i j≠0 := inv_ne_zero (sub_ne_zero.mpr (η_ne_one k hne).symm)
theorem B_ne_zero (k : ℕ) {i j : Fin (2+k)} (hne : i≠j) : B k i j≠0 := by
  apply div_ne_zero (pow_ne_zero _ ?_) (sub_ne_zero.mpr (η_ne_one k hne).symm)
  unfold η
  apply mul_ne_zero
  · intro h; have := rFin_unit k i; simp [h] at this
  · exact rFin_nonzero k j

theorem coeffP_swap (k : ℕ) {i j : Fin (2+k)} (hne : i≠j) :
    coeffP k (swap i j) = -(offP k j i*offP k i j) := by
  classical
  unfold coeffP
  rw [Equiv.Perm.support_swap hne,Equiv.Perm.sign_swap hne,
    Finset.prod_insert (by simpa using hne),Finset.prod_singleton]
  simp

/-- The Laurent exponent 2 in a transposition comes only from the pair
of infinite-order roots. The expression is symmetric in i,j. -/
theorem swap_coeff_two (k : ℕ) {i j : Fin (2+k)} (hne : i≠j) :
    (coeffP k (swap i j)).coeff 2 =
      (if tag k j-tag k i=2 then A k j i*B k i j else 0)+
      (if tag k i-tag k j=2 then B k j i*A k i j else 0) := by
  rw [coeffP_swap k hne]
  unfold offP
  rw [sub_mul,mul_sub,mul_sub]
  -- directly expand and read the four monomial coefficients
  simp only [AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.coeff_neg,
    AddMonoidAlgebra.coeff_sub,AddMonoidAlgebra.coeff_single,Finsupp.neg_apply,
    Finsupp.sub_apply,Finsupp.single_apply,zero_add,add_zero]
  have h : tag k i-tag k j + (tag k j-tag k i)=0 := by ring
  rw [h]
  simp
  ring

theorem chosen_swap_coeff (k : ℕ) :
    (coeffP k (swap (minusI k) (plusI k))).coeff 2 =
      A k (plusI k) (minusI k)*B k (minusI k) (plusI k) := by
  rw [swap_coeff_two k (plus_minus_ne k).symm]
  rw [(tag_minus_iff k _).mpr rfl,(tag_plus_iff k _).mpr rfl]
  norm_num

theorem chosen_swap_coeff_ne (k : ℕ) :
    (coeffP k (swap (minusI k) (plusI k))).coeff 2≠0 := by
  rw [chosen_swap_coeff]
  exact mul_ne_zero (A_ne_zero _ (plus_minus_ne k)) (B_ne_zero _ (plus_minus_ne k).symm)

theorem other_swap_coeff_zero (k : ℕ) {i j : Fin (2+k)} (hne : i≠j)
    (hnot : swap i j≠swap (minusI k) (plusI k)) :
    (coeffP k (swap i j)).coeff 2=0 := by
  rw [swap_coeff_two k hne]
  have h1 : tag k j-tag k i≠2 := by
    intro he
    obtain ⟨rfl,rfl⟩ := (tag_difference_two k i j).mp he
    exact hnot rfl
  have h2 : tag k i-tag k j≠2 := by
    intro he
    obtain ⟨rfl,rfl⟩ := (tag_difference_two k j i).mp he
    exact hnot (swap_comm _ _)
  simp [h1,h2]

theorem signal_coeff (k d : ℕ) (e : ℤ) :
    ((signal k).coeff d).coeff e =
      ∑ σ : Perm (Fin (2+k)), if d=2+k-σ.support.card then (coeffP k σ).coeff e else 0 := by
  unfold signal
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  -- Laurent coefficients commute with finite sums
  rw [AddMonoidAlgebra.coeff_sum]
  simp only [Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro σ hσ
  split_ifs <;> simp [*]

theorem signal_chosen (k : ℕ) :
    ((signal k).coeff k).coeff 2=(coeffP k (swap (minusI k) (plusI k))).coeff 2 := by
  classical
  rw [signal_coeff]
  have hs : (swap (minusI k) (plusI k)).support.card=2 := Equiv.Perm.card_support_swap (plus_minus_ne k).symm
  rw [Finset.sum_eq_single (swap (minusI k) (plusI k))]
  · rw [if_pos (by omega : k=2+k-(swap (minusI k) (plusI k)).support.card)]
  · intro σ hσ hne
    by_cases h : k=2+k-σ.support.card
    · have hcard : σ.support.card≤2+k := by
        simpa using Finset.card_le_univ σ.support
      have hh : σ.support.card=2 := by omega
      obtain ⟨i,j,hij,rfl⟩ := Equiv.Perm.card_support_eq_two.mp hh
      rw [if_pos h]
      exact other_swap_coeff_zero k hij hne
    · simp [h]
  · simp

theorem signal_nonzero_frequency (k : ℕ) : ((signal k).coeff k).coeff 2≠0 := by
  rw [signal_chosen]
  exact chosen_swap_coeff_ne k

#print axioms TDBF.signal_nonzero_frequency
end TDBF
