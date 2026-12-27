import Jordan.Gaussian
import Jordan.Certificate

namespace Jordan
open Finset
open scoped Classical
noncomputable section

lemma trial_prime {p : ℕ} (hp : p.Prime) : trial p = true := by
  have ht : p-1 < p := Nat.sub_lt hp.pos (by decide)
  exact beq_iff_eq.mpr (hp.coprime_factorial_of_lt ht).gcd_eq_one

lemma big_prime {p : ℕ} (hp : p.Prime) (h : 200 < p) : Nat.Coprime p wheel :=
  hp.coprime_iff_not_dvd.mpr (fun hd => h.not_ge (hp.dvd_factorial.mp (hd.trans wheel_dvd)))

lemma sieve_prime {n : ℕ} (h : (4*n+1).Prime) : slots n = 2 := by
  by_cases hq : 4*n+1 ≤ 200
  · simp [slots,hq,trial_prime h]
  · simp [slots,(big_prime h (by omega)).gcd_eq_one]

lemma sieve_square {n p : ℕ} (h : p.Prime) (hp : p%4 = 3) (he : 4*n+1 = p^2) :
    1 ≤ slots n := by
  let g := (p^2).gcd wheel
  by_cases hg : g = 1
  · simp [slots,he,show (p^2).gcd wheel = 1 from hg]
  have hsmall : p ≤ 200 := by
    by_contra! hu
    exact hg ((big_prime h hu).pow_left 2).gcd_eq_one
  have hg' : g = p := by
    obtain ⟨k,hk,hg'⟩ := (Nat.dvd_prime_pow h).mp (show g ∣ p^2 from Nat.gcd_dvd_left _ _)
    interval_cases k
    · exact (hg (hg'.trans (pow_zero _))).elim
    · exact hg'.trans (pow_one _)
    · exact (wheel_sq p h.two_le hsmall (hg' ▸ (show g ∣ wheel from Nat.gcd_dvd_right _ _))).elim
  simp only [slots,he,show (p^2).gcd wheel = p from hg',←pow_two,hp,trial_prime h]
  split <;> norm_num

private lemma above {n p : ℕ} (hn : 9240 < n) (hp : p.Prime)
    (he : 4*n+1 = p ∨ 4*n+1 = p^2) : rough n = 2 := by
  have h : 11 < p := by
    by_contra! hh
    have : p^2 ≤ 11^2 := Nat.pow_le_pow_left hh 2
    omega
  have hc : p.Coprime 1155 :=
    hp.coprime_iff_not_dvd.mpr fun hd =>
      h.not_ge (hp.dvd_factorial.mp (hd.trans (by decide : 1155 ∣ Nat.factorial 11)))
  rcases he with he|he
  · simp [rough,he,hc.gcd_eq_one]
  · simp [rough,he,(hc.pow_left 2).gcd_eq_one]

lemma norm_index {A : J} (h : Prime A) (ho : ¬delta ∣ gen A) :
    0 < Ideal.absNorm A / 4 ∧ Ideal.absNorm A = 4*(Ideal.absNorm A / 4)+1 := by
  rw [norm_gen]
  have hn : N (gen A) ≠ 1 := fun he => (prime_gen h).not_unit (Zsqrtd.norm_eq_one_iff.mp he)
  exact ⟨by have := odd_norm ho; omega,odd_norm ho⟩

/-- At most two ideals above a split prime, and one at an inert square.
No existence result for split primes is needed. -/
lemma norm_count {P : Type} (A : P → J) (hi : Function.Injective A)
    (hp : ∀ x, Prime (A x)) (s : Finset P) (n : ℕ)
    (he : ∀ x ∈ s, N (gen (A x)) = 4*n+1) :
    s.card ≤ if n ≤ 9240 then slots n else rough n := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨x,hx⟩ := hs
  let z := gen (A x)
  have h2 : s.card ≤ 2 := by
    refine (card_le_card_of_injOn (t := {principal z,principal (star z)}) A ?_
      hi.injOn).trans card_le_two
    intro y hy
    have hy' := he y hy
    have hass := equal_norm (prime_gen (hp y)) (hy'.trans (he x hx).symm)
    rw [mem_coe, mem_insert, mem_singleton]
    rw [← span_gen (A y), principal, principal, principal,
      Ideal.span_singleton_eq_span_singleton, Ideal.span_singleton_eq_span_singleton]
    exact hass
  rcases prime_shape (prime_gen (hp x)) with hq | ⟨p,hpr,hmod,hsq⟩
  · rw [he x hx] at hq
    split
    · rw [sieve_prime hq]; exact h2
    · rw [above (by omega) hq (Or.inl rfl)]; exact h2
  have hq := (he x hx).symm.trans hsq
  split
  · refine le_trans ?_ (sieve_square hpr hmod hq)
    have only_one (y) (hy : y ∈ s) : A y = principal (p:G) := by
      have hy' := (he y hy).trans hq
      have hdiv : gen (A y) ∣ (p:G)^2 := by
        rw [← Nat.cast_pow, ← hy', norm_cast]
        exact dvd_mul_right _ _
      have h := prime_gen (hp y)
      have hass := assoc_norm h.ne_zero (h.dvd_of_dvd_pow hdiv) (by rw [norm_nat,hy'])
      rw [← span_gen (A y)]
      exact Ideal.span_singleton_eq_span_singleton.mpr hass
    exact card_le_one.mpr (fun y hy z hz => hi ((only_one y hy).trans (only_one z hz).symm))
  · rw [above (by omega) hpr (Or.inr hq)]; exact h2

end
end Jordan
