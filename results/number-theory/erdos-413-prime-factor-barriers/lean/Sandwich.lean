import Tilt

open scoped BigOperators
namespace BalancedPrimeMass

def primeRangeCount (z n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun p => Nat.Prime p ∧ z<p)).card

open scoped Classical in
theorem count_q_cofactor (s : Finset ℕ) {x z : ℕ}
    (hxs : x≤z*z) (hs : ∀ p∈s, p≤z) :
    ((Finset.Icc 1 x).filter (Mixed (fun p => p∈s) z)).card =
    ((Finset.Icc 1 x).filter (Supported (fun p => p∈s))).card +
      ∑ m∈(Finset.Icc 1 (x/(z+1))).filter (Supported (fun p => p∈s)),
        primeRangeCount z (x/m) := by
  rw [count_mixed hxs hs, swap_large_prime_sum]
  rfl

open scoped Classical in
theorem count_r_cofactor (s : Finset ℕ) {x z : ℕ}
    (hxs : x≤z*z) (hs : ∀ p∈s, Nat.Prime p ∧ p≤z) :
    ((Finset.Icc 1 x).filter (Supported (fun p => p≤z ∧ p∉s))).card +
      (∑ m∈(Finset.Icc 1 (x/(z+1))).filter (Avoid s), primeRangeCount z (x/m)) =
      ((Finset.Icc 1 x).filter (Avoid s)).card := by
  unfold primeRangeCount
  rw [← swap_large_prime_sum]
  exact count_complement s hxs hs

open scoped Classical in
theorem q_sandwich (s : Finset ℕ) {x z u : ℕ} (hxs : x≤z*z)
    (hs : ∀ p∈s, Nat.Prime p ∧ p≤z) (hu : u≤x/(z+1))
    {a b c : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (upper : ∀ m∈Finset.Icc 1 (x/(z+1)), (primeRangeCount z (x/m) : ℝ) ≤ a/m)
    (lower : ∀ m∈Finset.Icc 1 u, b/m-c ≤ (primeRangeCount z (x/m) : ℝ)) :
    let Q := (((Finset.Icc 1 x).filter (Mixed (fun p => p∈s) z)).card : ℝ)
    let U := tiltedProduct s (-1)
    (b*(∑ m∈(Finset.Icc 1 u).filter (Supported (fun p => p∈s)), (m:ℝ)⁻¹) - c*u ≤ Q) ∧
      Q ≤ ((Finset.Icc 1 x).filter (Supported (fun p => p∈s))).card + a*U := by
  classical
  dsimp only
  constructor
  · rw [count_q_cofactor s hxs (fun p hp => (hs p hp).2),Nat.cast_add,Nat.cast_sum]
    let T := (Finset.Icc 1 u).filter (Supported (fun p => p∈s))
    let W := (Finset.Icc 1 (x/(z+1))).filter (Supported (fun p => p∈s))
    have hTW : T ⊆ W := by
      intro m hm
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1,hm2⟩ := Finset.mem_Icc.mp h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1,hm2.trans hu⟩,h2⟩
    have hTc : T.card ≤ u := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    have ht := Finset.sum_le_sum (fun m (hm : m∈T) => lower m (Finset.mem_filter.mp hm).1)
    have hW : (∑ m∈T, (primeRangeCount z (x/m) : ℝ)) ≤
      ∑ m∈W,(primeRangeCount z (x/m) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hTW (by intros; positivity)
    have hct : c*(T.card:ℝ) ≤ c*u := mul_le_mul_of_nonneg_left (by exact_mod_cast hTc) hc
    have ht' : b * (∑ m∈T,(m:ℝ)⁻¹)-c*T.card ≤ ∑ m∈T,(primeRangeCount z (x/m) : ℝ) := by
      simpa only [Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
        div_eq_mul_inv,mul_comm (T.card:ℝ) c] using ht
    change b*(∑ m∈T,(m:ℝ)⁻¹)-c*u ≤ (_ : ℝ)+∑ m∈W,(primeRangeCount z (x/m) : ℝ)
    have h0 : 0≤ (((Finset.Icc 1 x).filter (Supported (fun p => p∈s))).card : ℝ) := by positivity
    linarith only [ht',hW,hct,h0]
  · rw [count_q_cofactor s hxs (fun p hp => (hs p hp).2),Nat.cast_add,Nat.cast_sum]
    apply add_le_add_right
    refine (Finset.sum_le_sum (fun m hm => upper m (Finset.mem_filter.mp hm).1)).trans ?_
    simp_rw [div_eq_mul_inv,← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ ha
    simpa only [tiltedProduct,Real.rpow_neg_one] using
      weighted_count_upper s (fun p hp => (hs p hp).1) (r := -1) (by norm_num) (x/(z+1))

open scoped Classical in
theorem r_large_removal (s : Finset ℕ) (x z : ℕ) (hs : ∀ p∈s, Nat.Prime p)
    {a : ℝ} (ha : 0≤a)
    (upper : ∀ m∈Finset.Icc 1 (x/(z+1)), (primeRangeCount z (x/m) : ℝ)≤a/m) :
    (∑ m∈(Finset.Icc 1 (x/(z+1))).filter (Avoid s), (primeRangeCount z (x/m) : ℝ)) ≤
      a * ∏ p∈((Finset.Icc 1 (x/(z+1))).filter (fun p => Nat.Prime p ∧ p∉s)), (1-(p:ℝ)⁻¹)⁻¹ := by
  refine (Finset.sum_le_sum (fun m hm => upper m (Finset.mem_filter.mp hm).1)).trans ?_
  simp_rw [div_eq_mul_inv,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (avoidance_harmonic_bound s hs (x/(z+1))) ha

#print axioms q_sandwich
#print axioms r_large_removal
end BalancedPrimeMass
