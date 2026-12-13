import QExplicit

open scoped BigOperators
namespace BalancedPrimeMass

theorem euler_factor_pos {p : ℕ} (hp : Nat.Prime p) : 0 < 1-(p:ℝ)⁻¹ := by
  have hn : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hn)

theorem product_pos_of_primes (s : Finset ℕ) (hs : ∀ p∈s, Nat.Prime p) :
    0 < tiltedProduct s (-1) := by
  unfold tiltedProduct
  simp_rw [Real.rpow_neg_one]
  exact Finset.prod_pos (fun p hp => inv_pos.mpr (euler_factor_pos (hs p hp)))

theorem reciprocal_euler_product (s : Finset ℕ) (hs : ∀ p∈s, Nat.Prime p) :
    (∏ p∈s, (1-(p:ℝ)⁻¹)) * tiltedProduct s (-1) = 1 := by
  simp only [tiltedProduct,Real.rpow_neg_one]
  rw [Finset.prod_inv_distrib]
  exact mul_inv_cancel₀ (Finset.prod_pos (fun p hp => euler_factor_pos (hs p hp))).ne'

theorem complementary_euler_product (s : Finset ℕ) (t : ℕ)
    (hs : ∀ p∈s, Nat.Prime p ∧ p≤t) :
    tiltedProduct s (-1) *
      (∏ p∈((Finset.Icc 1 t).filter (fun p => Nat.Prime p ∧ p∉s)), (1-(p:ℝ)⁻¹)⁻¹) =
    tiltedProduct (Nat.primesLE t) (-1) := by
  have hsub : s ⊆ Nat.primesLE t := fun p hp => Nat.mem_primesLE.mpr ⟨(hs p hp).2,(hs p hp).1⟩
  have heq : (Finset.Icc 1 t).filter (fun p => Nat.Prime p ∧ p∉s) = Nat.primesLE t \ s := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_sdiff,Finset.mem_Icc,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_,ht⟩,hp,hn⟩
      exact ⟨⟨ht,hp⟩,hn⟩
    · rintro ⟨⟨ht,hp⟩,hn⟩
      exact ⟨⟨hp.one_le,ht⟩,hp,hn⟩
  rw [heq]
  simp only [tiltedProduct,Real.rpow_neg_one]
  rw [mul_comm,Finset.prod_sdiff hsub]

open scoped Classical in
theorem r_normalized (s : Finset ℕ) {x z : ℕ} (hz : 1 < z) (hzx : z ≤ x)
    (hxs : x ≤ z*z) (hs : ∀ p∈s, Nat.Prime p ∧ p≤z) (k : ℕ)
    (hst : ∀ p∈s, p ≤ x/(z+1)) {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1)
    (pnt : ∀ n : ℕ, z ≤ n → n ≤ x →
      (1-ε)*(n:ℝ)/Real.log n ≤ (Nat.primeCounting n:ℝ) ∧
      (Nat.primeCounting n:ℝ) ≤ (1+ε)*(n:ℝ)/Real.log n) :
    let R := (((Finset.Icc 1 x).filter (Supported (fun p => p≤z ∧ p∉s))).card : ℝ)
    let E : ℝ := (∑ j∈Finset.range (k+1), (s.card.choose j : ℝ)) +
      2*x*((∑ p∈s, (1 : ℝ)/p)^(k+1) / ((k+1).factorial : ℝ))
    let U := tiltedProduct s (-1)
    |R*U/x-1| ≤ E*U/x+(1+ε)/Real.log z * tiltedProduct (Nat.primesLE (x/(z+1))) (-1) := by
  classical
  dsimp only
  let R := (((Finset.Icc 1 x).filter (Supported (fun p => p≤z ∧ p∉s))).card : ℝ)
  let U := tiltedProduct s (-1)
  let E : ℝ := (∑ j∈Finset.range (k+1), (s.card.choose j : ℝ)) +
    2*x*((∑ p∈s, (1 : ℝ)/p)^(k+1) / ((k+1).factorial : ℝ))
  let M := ∏ p∈s, (1-(p:ℝ)⁻¹)
  let W := ∏ p∈((Finset.Icc 1 (x/(z+1))).filter (fun p => Nat.Prime p ∧ p∉s)), (1-(p:ℝ)⁻¹)⁻¹
  have hx : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hU : 0 < U := product_pos_of_primes s (fun p hp => (hs p hp).1)
  have hM : M * U = 1 := reciprocal_euler_product s (fun p hp => (hs p hp).1)
  have hW : U * W = tiltedProduct (Nat.primesLE (x/(z+1))) (-1) :=
    complementary_euler_product s _ (fun p hp => ⟨(hs p hp).1,hst p hp⟩)
  have h : |R-x*M| ≤ E + ((1+ε)*(x:ℝ)/Real.log z)*W :=
    r_explicit_prime_window s hz hzx hxs hs k he he' pnt
  change |R*U/x-1| ≤ E*U/x+_
  rw [show R*U/x-1 = (R-x*M)*(U/x) by
    rw [sub_mul,show (x:ℝ)*M*(U/x) = 1 by calc
      _ = M*U := by field_simp
      _ = 1 := hM]
    ring,abs_mul,abs_of_nonneg (div_nonneg hU.le hx.le), ← hW]
  refine (mul_le_mul_of_nonneg_right h (div_nonneg hU.le hx.le)).trans ?_
  have eh : (E + (1+ε)*(x:ℝ)/Real.log z*W)*(U/x) =
      E*U/x+(1+ε)/Real.log z*(U*W) := by
    have hlog : Real.log (z:ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hz)).ne'
    field_simp
  exact eh.le

#print axioms r_normalized
end BalancedPrimeMass
