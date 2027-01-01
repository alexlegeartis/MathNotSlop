import Global
import Euler

noncomputable section
open scoped BigOperators Topology
open Filter Finset

namespace LS

theorem lower_endpoint_attained : aPrime (fun _ => none) = B := by
  exact (a_eq_prime (fun _ => none)).symm

theorem upper_endpoint_attained : aPrime (fun _ => some 0) = A := by
  exact (a_eq_prime (fun _ => some 0)).symm

theorem mixed_prime_bounds (k : Primes → Option ℕ) :
    B ≤ aPrime k ∧ aPrime k ≤ A := by
  rw [aPrime_eq_a]
  exact endpoints _

theorem mixed_prime_bands (k : Primes → Option ℕ) :
    aPrime k < (9963:ℝ)/10000 * A ∨ (9966:ℝ)/10000 * A < aPrime k := by
  rw [aPrime_eq_a]
  exact disjoint_bands _

theorem binary_local_formula {p : ℝ} (hp : 2 ≤ p) :
    localF p 1 = ∏' j : ℕ, (1-1/(p^(2^j)+1)^2) := by
  unfold localF
  apply tprod_congr
  intro j
  have hq : 2 ≤ q p 1 j := hp.trans (q_ge_p hp (by norm_num) j)
  rw [loss, r_one hq]
  norm_num [q, div_pow]

theorem upper_endpoint_binary_formula :
    A = (∏' p : Primes, ∏' j : ℕ, (1-1/(((p.val:ℕ):ℝ)^(2^j)+1)^2))/2 := by
  rw [← upper_endpoint_attained]
  unfold aPrime
  congr 1
  apply tprod_congr
  intro p
  change localF (p.val:ℝ) 1 = _
  exact binary_local_formula (by exact_mod_cast p.property.two_le)

theorem gap_strictly_inside :
    B < (9963:ℝ)/10000*A ∧ (9963:ℝ)/10000*A < (9966:ℝ)/10000*A ∧
    (9966:ℝ)/10000*A < A := by
  have h := A_large
  have hA := A_pos
  have hB := B_pos
  constructor
  · linarith
  constructor <;> linarith

theorem gap_empty (k : Primes → Option ℕ) :
    ¬ ((9963:ℝ)/10000*A < aPrime k ∧ aPrime k < (9966:ℝ)/10000*A) := by
  rcases mixed_prime_bands k with h | h <;> intro hk <;> linarith [hk.1,hk.2]

theorem nondense_endpoint_products :
    ¬ (Set.Icc B A ⊆ closure (Set.range aPrime)) := by
  let G := Set.Ioo ((9963:ℝ)/10000*A) ((9966:ℝ)/10000*A)
  have hs : Set.range aPrime ⊆ Gᶜ := by
    rintro x ⟨k,rfl⟩
    exact gap_empty k
  have hcl : IsClosed Gᶜ := isOpen_Ioo.isClosed_compl
  have hm : closure (Set.range aPrime) ⊆ Gᶜ := closure_minimal hs hcl
  let x := (99645:ℝ)/100000*A
  have hx : x ∈ G := by
    have h := A_pos
    exact ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hI : x ∈ Set.Icc B A := by
    exact ⟨(gap_strictly_inside.1.trans hx.1).le,
      (hx.2.trans gap_strictly_inside.2.2).le⟩
  intro h
  exact hm (h hI) hx

theorem lower_endpoint_numeric (basel : Basel) :
    B = 3/Real.pi^2 := by
  rw [← lower_endpoint_attained]
  unfold aPrime
  change (∏' p : Nat.Primes, low (p.val:ℝ))/2 = _
  rw [euler_at_two basel]
  ring

-- Full note statement, including the exact numerical left endpoint and
-- the literal source question.  The only explicit premise is Basel's
-- established series identity; all new product inequalities are unconditional.
theorem litsyn_shevelev_2007 (basel : Basel) :
    aPrime (fun _ => none) = 3/Real.pi^2 ∧
    aPrime (fun _ => some 0) = A ∧
    (∀ k : Primes → Option ℕ, 3/Real.pi^2 ≤ aPrime k ∧ aPrime k ≤ A) ∧
    3/Real.pi^2 < (9963:ℝ)/10000*A ∧
    (9963:ℝ)/10000*A < (9966:ℝ)/10000*A ∧
    (9966:ℝ)/10000*A < A ∧
    (∀ k : Primes → Option ℕ,
      aPrime k < (9963:ℝ)/10000*A ∨ (9966:ℝ)/10000*A < aPrime k) ∧
    ¬ (Set.Icc (3/Real.pi^2) A ⊆ closure (Set.range aPrime)) := by
  rw [← lower_endpoint_numeric basel]
  exact ⟨lower_endpoint_attained, upper_endpoint_attained,
    mixed_prime_bounds, gap_strictly_inside.1, gap_strictly_inside.2.1,
    gap_strictly_inside.2.2, mixed_prime_bands, nondense_endpoint_products⟩

#print axioms bounded_multipliable
#print axioms one_sub_sum_bound_le_tprod
#print axioms tail_loss_bound
#print axioms local_ge_low
#print axioms local_one_ge_L
#print axioms local_ge2_le_U
#print axioms U_lt_L
#print axioms F_lt_binary
#print axioms smallPrime_filter
#print axioms smallPrime_sum
#print axioms tail_product_bound
#print axioms a_eq_prime
#print axioms aPrime_eq_a
#print axioms B_pos
#print axioms A_large
#print axioms mixed_prime_bounds
#print axioms mixed_prime_bands
#print axioms upper_endpoint_binary_formula
#print axioms gap_strictly_inside
#print axioms gap_empty
#print axioms nondense_endpoint_products
#print axioms euler_at_two
#print axioms lower_endpoint_numeric
#print axioms litsyn_shevelev_2007

end LS
