import ShortValuation

open scoped BigOperators
namespace ErdosMultiplicity
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

theorem dZero_prime_times_prime_pow {r j : ℕ} (hr : r.Prime) (hj : j.Prime)
    (hne : j≠r) : dZero (j*r^j)=j := by
  unfold dZero
  rw [Nat.primeFactors_mul hj.ne_zero (pow_ne_zero _ hr.ne_zero),
    Nat.Prime.primeFactors hj,Nat.primeFactors_prime_pow (Nat.ne_of_gt hj.pos) hr]
  rw [Finset.singleton_union,Finset.prod_insert (by simpa using hne),Finset.prod_singleton]
  rw [Nat.factorization_mul hj.ne_zero (pow_ne_zero _ hr.ne_zero),Finsupp.add_apply,Finsupp.add_apply]
  have h₁ : j.factorization r=0 := by
    rw [hj.factorization,Finsupp.single_eq_of_ne (Ne.symm hne)]
  have h₂ : (r^j).factorization j=0 := by
    rw [Nat.factorization_pow,Finsupp.smul_apply,hr.factorization,Finsupp.single_eq_of_ne hne,smul_zero]
  rw [hj.factorization_self,Nat.factorization_pow_self hr,h₁,h₂]
  simp

theorem prescribed_short_mark (D L a y P H j : ℕ) (s : Finset ℕ) (h : ℕ→ℕ)
    (hLT : L∣D.factorial) (hL : 0<L) (hD : H*L≤D) (hHD : H<D.factorial)
    (hj : 0<j) (hjH : j≤H) (hPH : H≤P)
    (hs : ∀ p∈s, p.Prime ∧ P<p ∧ (h p).Prime ∧ h p≤H)
    (hinj : Set.InjOn h s)
    (haux : ∀ p∈s, p^(h p+1)∣L ∧ a ≡ h p + p^h p [MOD p^(h p+1)])
    (hsmall : ∀ p, p.Prime → p≤P → p^(H+1)∣L ∧ p^(H+1)∣a)
    (hy : y ≡ a [MOD L])
    (hu : ∀ p, p.Prime → P<p → p∉s → ¬(p^2∣D.factorial ∧ p^2∣y+D.factorial-j)) :
    divisorProfile D (y+D.factorial-j)=j ↔ j=1 ∨ j∈s.image h := by
  classical
  let T := D.factorial
  let n := y+T-j
  let B := s.filter fun r=>h r=j
  let w := ∏ r∈B, r^j
  let m := j*w
  have hn : 0<n := by dsimp[n]; omega
  have hm : 0<m := Nat.mul_pos hj (Finset.prod_pos (fun r hr =>
    Nat.pow_pos (hs _ (Finset.mem_filter.mp hr).1).1.pos))
  have hB (r : ℕ) (hr : r∈B) : B={r} := by
    apply Finset.eq_singleton_iff_unique_mem.2
    exact ⟨hr,fun t ht=>hinj (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp hr).1
      ((Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp hr).2.symm)⟩
  have hW : w∣L := by
    by_cases hne : B.Nonempty
    · obtain ⟨r,hr⟩ := hne
      dsimp[w]
      rw [hB r hr,Finset.prod_singleton]
      have hhr := (Finset.mem_filter.mp hr).2
      have K := (haux r (Finset.mem_filter.mp hr).1).1
      rw [hhr] at K
      exact (pow_dvd_pow r (by omega)).trans K
    · simp [w,Finset.not_nonempty_iff_eq_empty.mp hne]
  have hmD : m≤D := (Nat.mul_le_mul hjH (Nat.le_of_dvd hL hW)).trans hD
  have hMf (p : ℕ) : m.factorization p = j.factorization p + if p∈B then j else 0 := by
    unfold m
    have hw : w≠0 := by
      exact (Nat.pos_of_ne_zero (show w ≠ 0 from (Nat.mul_ne_zero_iff.mp hm.ne').2)).ne'
    rw [Nat.factorization_mul hj.ne' hw,Finsupp.add_apply]
    congr 1
    by_cases hne : B.Nonempty
    · obtain ⟨r,hr⟩ := hne
      have hrp := (hs r (Finset.mem_filter.mp hr).1).1
      dsimp[w]
      rw [hB r hr,Finset.prod_singleton]
      by_cases hh : p=r
      · subst p
        simp [hrp.factorization_self]
      · simp [hh,Nat.factorization_pow,hrp.factorization]
    · have h0 := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [w,h0]
  have hv : ∀ p, max 1 ((T.gcd n).factorization p)=max 1 (m.factorization p) := by
    intro p
    rw [hMf]
    by_cases hp : p.Prime
    · by_cases hPs : p≤P
      · obtain ⟨hml,haa⟩ := hsmall p hp hPs
        have hnot : p∉B := fun z=>(not_lt_of_ge hPs) (hs p (Finset.mem_filter.mp z).1).2.1
        rw [if_neg hnot,add_zero]
        rw [small_prime_short_sieve T L y a j p H hp hLT hj hjH hHD haa hml hy]
      · have hvj : j.factorization p=0 := by
          by_contra hb
          have hd : p∣j := by simpa using (hp.pow_dvd_iff_le_factorization hj.ne').mpr (Nat.pos_of_ne_zero hb)
          have := Nat.le_of_dvd hj hd
          omega
        rw [hvj,zero_add]
        by_cases hpS : p∈s
        · have HH := hs p hpS
          obtain ⟨hd,hcon⟩ := haux p hpS
          rw [aux_prime_short_sieve T L y a j p H (h p) hp hLT hj hjH hHD
            (by omega) HH.2.2.1.pos HH.2.2.2 hcon hd hy]
          by_cases hjp : j=h p
          · simp [hjp,B,hpS]
          · simp [hjp,Ne.symm hjp,B,hpS]
        · have hnot : p∉B := fun hP=>(hpS (Finset.mem_filter.mp hP).1)
          rw [if_neg hnot,max_zero]
          exact uncontrolled_prime_short_sieve T n p hp (Nat.factorial_pos D) hn (hu p hp (by omega) hpS)
    · have hno : p∉B := fun z=>hp (hs p (Finset.mem_filter.mp z).1).1
      simp [hno,Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [short_offset_exact_from_exponents D n m hm hmD hv]
  by_cases hne : B.Nonempty
  · obtain ⟨r,hr⟩ := hne
    obtain ⟨hrs,hrj⟩ := Finset.mem_filter.mp hr
    have hp := hs r hrs
    have hjp : j.Prime := hrj ▸ hp.2.2.1
    have hne' : j≠r := by omega
    have he : j∈s.image h := Finset.mem_image.mpr ⟨r,hrs,hrj⟩
    simp only [m,w,hB r hr,Finset.prod_singleton]
    rw [dZero_prime_times_prime_pow hp.1 hjp hne']
    simp [he]
  · have hb := Finset.not_nonempty_iff_eq_empty.mp hne
    have hno : j∉s.image h := by
      intro hx
      obtain ⟨r,hr,hrj⟩ := Finset.mem_image.mp hx
      exact hne ⟨r,Finset.mem_filter.mpr ⟨hr,hrj⟩⟩
    simp only [m,w,hb,Finset.prod_empty,mul_one,hno,or_false]
    constructor
    · intro he
      by_contra hn
      have K := dZero_lt_n (show 1<j by omega)
      omega
    · rintro rfl
      simp [dZero]

#print axioms prescribed_short_mark
end ErdosMultiplicity
