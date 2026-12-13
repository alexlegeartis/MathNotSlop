import SymmetricBound

open scoped BigOperators
namespace BalancedPrimeMass

def es (s : Finset ℕ) (w : ℕ → ℚ) (j : ℕ) := ∑ t∈s.powersetCard j, ∏ p∈t,w p

def truncEuler (s : Finset ℕ) (w : ℕ → ℚ) (k : ℕ) :=
    ∑ j∈Finset.range (k+1), (-1 : ℚ)^j * es s w j

def euler (s : Finset ℕ) (w : ℕ → ℚ) := ∏ p∈s, (1-w p)

theorem es_zero (s : Finset ℕ) (w : ℕ → ℚ) : es s w 0 = 1 := by simp [es]

theorem es_insert {s : Finset ℕ} {a : ℕ} (ha : a∉s) (w : ℕ → ℚ) (j : ℕ) :
    es (insert a s) w (j+1) = es s w (j+1) + w a*es s w j := by
  have hnot (t : Finset ℕ) (ht : t∈s.powersetCard j) : a∉t :=
    fun hh => ha ((Finset.mem_powersetCard.mp ht).1 hh)
  unfold es
  rw [Finset.powersetCard_succ_insert ha j,Finset.sum_union]
  · rw [Finset.sum_image (fun t ht u hu h => by
      have e := congrArg (fun s : Finset ℕ => s.erase a) h
      simpa [Finset.erase_insert,hnot t ht,hnot u hu] using e)]
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun t ht => Finset.prod_insert (hnot t ht))
  · apply Finset.disjoint_left.mpr
    intro t ht hmap
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hmap
    exact ha ((Finset.mem_powersetCard.mp ht).1 (Finset.mem_insert_self a u))

theorem trunc_insert {s : Finset ℕ} {a : ℕ} (ha : a∉s) (w : ℕ → ℚ) (k : ℕ) :
    truncEuler (insert a s) w (k+1) = truncEuler s w (k+1) - w a*truncEuler s w k := by
  unfold truncEuler
  rw [Finset.sum_range_succ',Finset.sum_range_succ' (n:=k+1)]
  simp only [es_zero,pow_zero,one_mul]
  simp_rw [es_insert ha w,pow_succ,mul_add]
  rw [Finset.sum_add_distrib,Finset.mul_sum]
  have h2 : (∑ x ∈ Finset.range (k+1), (-1 : ℚ)^x * -1 * (w a * es s w x)) =
            ∑ x ∈ Finset.range (k+1), -(w a * ((-1 : ℚ)^x * es s w x)) := by
    apply Finset.sum_congr rfl; intro _ _; ring
  rw [h2,Finset.sum_neg_distrib]
  ring

def signedTail (s : Finset ℕ) (w : ℕ → ℚ) (k : ℕ) :=
  (-1 : ℚ)^(k+1)*(euler s w - truncEuler s w k)

theorem signedTail_insert {s : Finset ℕ} {a : ℕ} (ha : a∉s) (w : ℕ → ℚ) (k : ℕ) :
    signedTail (insert a s) w k = (1-w a)*signedTail s w k + w a*es s w k := by
  unfold signedTail euler
  rw [Finset.prod_insert ha]
  cases k with
  | zero => simp [truncEuler,es_zero]; ring
  | succ k =>
    rw [trunc_insert ha,show truncEuler s w (k+1)=truncEuler s w k+(-1 : ℚ)^(k+1)*es s w (k+1) by
      unfold truncEuler; rw [Finset.sum_range_succ]]
    rw [pow_succ (-1 : ℚ) (k+1)]
    have hh : ((-1 : ℚ)^(k+1))^2=1 := by
      rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
    calc
      _ = (1-w a)*(((-1 : ℚ)^(k+1)*(-1)) *
          ((∏ p∈s, (1-w p))-(truncEuler s w k+(-1 : ℚ)^(k+1)*es s w (k+1)))) +
          w a*((-1 : ℚ)^(k+1))^2*es s w (k+1) := by ring
      _ = _ := by rw [hh,mul_one]

theorem signedTail_bound (s : Finset ℕ) (w : ℕ → ℚ) (k : ℕ)
    (hw : ∀ p∈s, 0≤w p ∧ w p≤1) :
    0 ≤ signedTail s w k ∧ signedTail s w k ≤ es s w (k+1) := by
  induction s using Finset.induction_on with
  | empty =>
    have es0 (j : ℕ) : es ∅ w j = if j=0 then 1 else 0 := by
      split_ifs with hj
      · simp [hj,es_zero]
      · have h : (∅ : Finset ℕ).card < j := by simp; omega
        simp [es,Finset.powersetCard_eq_empty.mpr h]
    have ht : truncEuler ∅ w k = 1 := by
      unfold truncEuler
      simp_rw [es0,mul_ite,mul_zero]
      simp
    simp [signedTail,euler,ht,es0]
  | @insert a s ha ih =>
    have hwa := hw a (Finset.mem_insert_self a s)
    have hws p (hp : p∈s) := hw p (Finset.mem_insert_of_mem hp)
    have h := ih hws
    have es0 : 0≤es s w k := Finset.sum_nonneg (fun t ht =>
      Finset.prod_nonneg (fun p hp => (hws p ((Finset.mem_powersetCard.mp ht).1 hp)).1))
    rw [signedTail_insert ha,es_insert ha]
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hwa.2) h.1) (mul_nonneg hwa.1 es0)
    · have hh : 0≤w a * signedTail s w k := mul_nonneg hwa.1 h.1
      nlinarith only [h.2,hh]

#print axioms signedTail_bound

open scoped Classical in
theorem uniform_avoidance_error (s : Finset ℕ) (hs : ∀ p∈s, Nat.Prime p) (x k : ℕ) :
    |(((Finset.Icc 1 x).filter (fun n => ∀ p∈s, ¬ p ∣ n)).card : ℚ) -
      x * euler s (fun p => 1/(p : ℚ))| ≤
      (∑ j∈Finset.range (k+1), (s.card.choose j : ℚ)) +
      2*x*((∑ p∈s, (1 : ℚ)/p)^(k+1) / ((k+1).factorial : ℚ)) := by
  classical
  let w (p : ℕ) : ℚ := 1/(p : ℚ)
  let A : ℚ := (((Finset.Icc 1 x).filter (fun n => ∀ p∈s, ¬p ∣ n)).card : ℚ)
  have hw (p : ℕ) (hp : p∈s) : 0 ≤ w p ∧ w p ≤ 1 := by
    have h : (1 : ℚ) ≤ p := by exact_mod_cast (hs p hp).pos
    have hpos : (0 : ℚ) < p := lt_of_lt_of_le (by norm_num) h
    exact ⟨by positivity, (div_le_iff₀ hpos).mpr (by simpa using h)⟩
  have he (t : Finset ℕ) : (∏ p∈t,w p) = 1/(∏ p∈t,p : ℕ) := by
    simp [w,Nat.cast_prod,one_div,Finset.prod_inv_distrib]
  have h1 : |(x : ℚ)*truncEuler s w k - A| ≤
      (∑ j∈Finset.range (k+1), (s.card.choose j : ℚ)) + x*es s w (k+1) := by
    have ht := truncated_sieve_with_floors s hs x k
    simp_rw [Finset.mul_sum] at ht
    dsimp [A,truncEuler,es]
    simp_rw [he,Finset.mul_sum]
    simpa only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm,one_mul] using ht
  have htb := signedTail_bound s w k hw
  have h2 : |euler s w-truncEuler s w k| ≤ es s w (k+1) := by
    have heq : |signedTail s w k| = |euler s w-truncEuler s w k| := by
      simp [signedTail,abs_mul,abs_pow]
    rw [← heq,abs_of_nonneg htb.1]
    exact htb.2
  have h3 : es s w (k+1) ≤ (∑ p∈s,w p)^(k+1)/((k+1).factorial : ℚ) := by
    apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos (k+1))).mpr
    rw [mul_comm]
    exact factorial_esym_le_pow s w (fun p hp => (hw p hp).1) (k+1)
  have hx : 0≤ (x : ℚ) := Nat.cast_nonneg _
  have h4 : |(x : ℚ)*truncEuler s w k - x*euler s w| ≤ x*es s w (k+1) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hx,abs_sub_comm]
    exact mul_le_mul_of_nonneg_left h2 hx
  change |A-x*euler s w| ≤ _
  rw [abs_sub_comm A]
  calc
    _ = |(x*euler s w-x*truncEuler s w k)+(x*truncEuler s w k-A)| := by congr 1; ring
    _ ≤ |x*euler s w-x*truncEuler s w k|+|x*truncEuler s w k-A| := abs_add_le _ _
    _ ≤ x*es s w (k+1)+((∑ j∈Finset.range (k+1), (s.card.choose j : ℚ)) + x*es s w (k+1)) := by
      rw [abs_sub_comm (x*euler s w)]
      exact add_le_add h4 h1
    _ ≤ _ := by
      have h5 := mul_le_mul_of_nonneg_left h3 hx
      dsimp [w] at h5
      linarith

#print axioms uniform_avoidance_error
end BalancedPrimeMass
