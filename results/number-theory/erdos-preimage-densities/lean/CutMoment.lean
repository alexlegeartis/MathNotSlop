import MomentDivisors

open scoped BigOperators
namespace ErdosMultiplicity
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

theorem divisorProfile_le_factorial_gcd (D n : ℕ) :
    divisorProfile D n ≤ dZero (D.factorial.gcd n) := by
  let m := D.factorial.gcd n
  have hm : 0<m := by dsimp [m]; exact Nat.gcd_pos_of_pos_left _ (Nat.factorial_pos _)
  have he : dZero m = divisorProfile m m := by
    symm
    exact divisorProfile_product m hm
  rw [he]
  unfold divisorProfile
  apply Finset.card_le_card
  intro d hd
  obtain ⟨hb,hp,hdiv⟩ := Finset.mem_filter.mp hd
  have hD : d≤D := by have := Finset.mem_range.mp hb;omega
  have hg : d∣m := Nat.dvd_gcd (Nat.dvd_factorial (powerful_pos hp) hD) hdiv
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Nat.le_of_dvd hm hg;omega), hp,hg⟩

theorem momentWeight_dvd_eq {n d : ℕ} (hn : 0<n) (_hd : 0<d) (h : d∣n) :
    momentWeight n d = momentWeight d d := by
  unfold momentWeight
  symm
  apply Finset.prod_subset (Nat.primeFactors_mono h hn.ne')
  intro p _ hp
  have ha : d.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
  simp [ha,localMomentWeight]

theorem cut_second_moment_bound (D n : ℕ) :
    divisorProfile D n ^ 2 ≤
      ∑ d ∈ (Finset.range (D.factorial+1)).filter (fun j => Powerful j∧j∣D.factorial∧j∣n),
        momentWeight d d := by
  let m := D.factorial.gcd n
  have hm : 0<m := Nat.gcd_pos_of_pos_left _ (Nat.factorial_pos _)
  have he := dZero_squared_weighted_divisors m hm
  let A := (Finset.range (m+1)).filter (fun j => Powerful j ∧ j∣m)
  let B := (Finset.range (D.factorial+1)).filter (fun j => Powerful j∧j∣D.factorial∧j∣n)
  have hAB : A = B := by
    ext d
    constructor
    · intro hd
      obtain ⟨_,hp,hg⟩ := Finset.mem_filter.mp hd
      have hF : d∣D.factorial := hg.trans (Nat.gcd_dvd_left _ _)
      have hn : d∣n := hg.trans (Nat.gcd_dvd_right _ _)
      have hh := Nat.le_of_dvd (Nat.factorial_pos D) hF
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp,hF,hn⟩
    · intro hd
      obtain ⟨_,hp,hF,hn⟩ := Finset.mem_filter.mp hd
      have hg : d∣m := Nat.dvd_gcd hF hn
      have hh := Nat.le_of_dvd hm hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp,hg⟩
  have hw : (∑ d : {j // j ∈ A}, momentWeight m d.1) = ∑ d ∈ A, momentWeight d d := by
    calc
      _ = ∑ d : {j // j ∈ A}, momentWeight d.1 d.1 := by
        apply Finset.sum_congr rfl
        intro d _
        obtain ⟨_, hp, hg⟩ := Finset.mem_filter.mp d.2
        exact momentWeight_dvd_eq hm (powerful_pos hp) hg
      _ = _ := by
        rw [←Finset.attach_eq_univ]
        exact Finset.sum_attach A (fun d => momentWeight d d)
  change dZero m ^ 2 = (∑ d : {j // j ∈ A}, momentWeight m d.1) at he
  rw [hw,hAB] at he
  exact (Nat.pow_le_pow_left (divisorProfile_le_factorial_gcd D n) 2).trans (by simpa [B] using he.le)

#print axioms cut_second_moment_bound
end ErdosMultiplicity
