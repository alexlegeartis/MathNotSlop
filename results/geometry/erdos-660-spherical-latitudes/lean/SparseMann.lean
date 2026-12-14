import LatitudeAssembly
namespace OSP.Erdos660
open scoped BigOperators

/-- Mann (1965), theorem 1, for at most five distinct torsion points.
    The product of primes at most the length divides 30. -/
abbrev MannFive := ∀ (s : Finset ℂ) (c : ℂ → ℚ),
  s.card≤5 → (∀ x∈s,torsion x) → (∀ x∈s,c x≠0) →
  (∑ x∈s,(c x:ℂ)*x)=0 →
  (∀ t⊂s,t.Nonempty→(∑ x∈t,(c x:ℂ)*x)≠0) →
  ∀ x∈s, ∀ y∈s, x^30=y^30

theorem coprime_root_powers {m n : ℕ} (H : m.Coprime n) {x y : ℂ}
    (hx : x≠0) (hy : y≠0) (hm : x^m=y^m) (hn : x^n=y^n) : x=y := by
  have E := Nat.gcd_eq_gcd_ab m n
  rw [H.gcd_eq_one] at E
  have E' : (1:ℤ)=(m:ℤ)*Nat.gcdA m n+(n:ℤ)*Nat.gcdB m n := by exact_mod_cast E
  calc
    x=x^(1:ℤ) := by simp
    _ = x^((m:ℤ)*Nat.gcdA m n+(n:ℤ)*Nat.gcdB m n) := by rw [←E']
    _ = y^((m:ℤ)*Nat.gcdA m n+(n:ℤ)*Nat.gcdB m n) := by
      rw [zpow_add₀ hx,zpow_add₀ hy,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,hm,hn,
        zpow_mul,zpow_mul,zpow_natCast,zpow_natCast]
    _ = y := by rw [←E',zpow_one]

theorem root_nonzero_of_period {m : ℕ} (hm : 0<m) {x : ℂ} (h : x^m=1) : x≠0 := by
  rintro rfl
  simp [zero_pow hm.ne'] at h

theorem sparse_indep (M : MannFive) {m : ℕ} (hm : 0<m) (hc : m.Coprime 30)
    (s : Finset ℂ) (c : ℂ → ℚ) (hs : s.card≤5)
    (ht : ∀ x∈s,x^m=1) (hz : (∑ x∈s,(c x:ℂ)*x)=0) :
    ∀ x∈s,c x=0 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s IH =>
    by_cases h : ∃ x∈s,c x=0
    · obtain ⟨x,hx,hcx⟩ := h
      have hh := IH (s.erase x) (Finset.erase_ssubset hx)
        ((Finset.card_le_card (Finset.erase_subset _ _)).trans hs)
        (fun y hy => ht y (Finset.mem_of_mem_erase hy))
        (by rwa [Finset.sum_erase_eq_sub (f:=fun y => (c y:ℂ)*y) hx, hcx,
          Rat.cast_zero,zero_mul,sub_zero])
      intro y hy
      by_cases hyx : y=x
      · simpa [hyx] using hcx
      · exact hh y (Finset.mem_erase.mpr ⟨hyx,hy⟩)
    push_neg at h
    have Hmin : ∀ t⊂s,t.Nonempty→(∑ x∈t,(c x:ℂ)*x)≠0 := by
      intro t hts ht' h0
      obtain ⟨x,hx⟩ := ht'
      exact h x (hts.le hx) (IH t hts ((Finset.card_le_card hts.le).trans hs)
        (fun y hy => ht y (hts.le hy)) h0 x hx)
    intro x hx
    have Hxx : ∀ y∈s, y=x := by
      intro y hy
      exact coprime_root_powers hc
        (root_nonzero_of_period hm (ht y hy)) (root_nonzero_of_period hm (ht x hx))
        ((ht y hy).trans (ht x hx).symm)
        (M s c hs (fun a ha => ⟨m,hm,ht a ha⟩) h hz Hmin y hy x hx)
    have E : s={x} := by
      ext y
      simp only [Finset.mem_singleton]
      exact ⟨Hxx y, fun hy => hy ▸ hx⟩
    rw [E,Finset.sum_singleton] at hz
    exact_mod_cast ((mul_eq_zero.mp hz).resolve_right (root_nonzero_of_period hm (ht x hx)))

#print axioms sparse_indep
end OSP.Erdos660
