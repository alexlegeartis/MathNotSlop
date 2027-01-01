import Local
open Finset
namespace LucasDensity

def firstProd (U : ℕ → ℤ) (l : ℕ) : ℕ := ∏ i ∈ range l, (U (i+1)).natAbs
def smallPrimes (U : ℕ → ℤ) (l : ℕ) : Finset ℕ := (firstProd U l).primeFactors

theorem firstProd_ne {U : ℕ → ℤ} (h : ∀ n, 0 < n → U n ≠ 0) (l : ℕ) :
    firstProd U l ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i hi
  exact mt Int.natAbs_eq_zero.mp (h _ (by omega))

theorem mem_small_if_rank {U : ℕ → ℤ} (h : ∀ n, 0 < n → U n ≠ 0)
    (p : ℕ) (hp : p.Prime) (D : RankData U p) (l : ℕ) (hr : D.rho ≤ l) :
    p ∈ smallPrimes U l := by
  have hpos : 0 < D.rho := by have := D.two; omega
  have hd : (p : ℤ) ∣ U D.rho := (D.hit _ hpos).mpr (dvd_refl _)
  have hd' : p ∣ (U D.rho).natAbs := Int.ofNat_dvd_left.mp hd
  have hm : D.rho-1 ∈ range l := by simp; omega
  have hprod := dvd_prod_of_mem (fun i => (U (i+1)).natAbs) hm
  rw [Nat.sub_add_cancel (by omega : 1 ≤ D.rho)] at hprod
  exact Nat.mem_primeFactors.mpr ⟨hp, hd'.trans hprod, firstProd_ne h l⟩

theorem no_bad_outside (source : RankSource) (P Q : ℤ) (hreg : Regular P Q)
    (l : ℕ) (hl : 0 < l) (p : ℕ) (hp : p.Prime)
    (hn : p ∉ smallPrimes (lucas P Q) l) (n : ℕ) :
    0 ≤ padicValRat p (catalan (lucas P Q) l n) := by
  letI : Fact p.Prime := ⟨hp⟩
  have h := hreg.2.2.2.2
  obtain ⟨h0,h1⟩ := source P Q hreg p hp
  by_cases hd : (p : ℤ) ∣ Q
  · rw [val_no_rank h p (h0 hd)]
  · obtain ⟨D⟩ := h1 hd
    by_cases hr : D.rho ≤ l
    · exact False.elim (hn (mem_small_if_rank h p hp D l hr))
    · exact rank_cutoff h p D l n hl (by omega)

def bad (U : ℕ → ℤ) (l X : ℕ) : Finset ℕ :=
  (range X).filter (fun n => (catalan U l n).den ≠ 1)

theorem bad_iff_not_integral {U : ℕ → ℤ} {l X n : ℕ} :
    n ∈ bad U l X ↔ n < X ∧ ¬ Integral (catalan U l n) := by
  have h : Integral (catalan U l n) ↔ (catalan U l n).den = 1 := by
    constructor
    · rintro ⟨z,hz⟩; rw [← hz, Rat.den_intCast]
    · intro hd; exact ⟨_, Rat.coe_int_num_of_den_eq_one hd⟩
  simp [bad,h]

theorem bad_cover (source : RankSource) (P Q : ℤ) (hreg : Regular P Q)
    (l : ℕ) (hl : 0 < l) (X : ℕ) :
    bad (lucas P Q) l X ⊆
      (smallPrimes (lucas P Q) l).biUnion (fun p => badP (lucas P Q) p l X) := by
  intro n hn
  obtain ⟨hn1,hn2⟩ := bad_iff_not_integral.mp hn
  by_contra hh
  apply hn2
  apply integer_of_nonnegative (catalan_ne hreg.2.2.2.2 l n)
  intro p hp
  by_cases hm : p ∈ smallPrimes (lucas P Q) l
  · by_contra ht
    have hb : n ∈ badP (lucas P Q) p l X := mem_filter.mpr ⟨mem_range.mpr hn1, lt_of_not_ge ht⟩
    exact hh (mem_biUnion.mpr ⟨p,hm,hb⟩)
  · exact no_bad_outside source P Q hreg l hl p hp hm n

end LucasDensity
