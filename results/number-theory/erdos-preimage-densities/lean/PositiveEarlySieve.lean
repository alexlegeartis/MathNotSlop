import PrimeSquareTail
import PositiveShift

open scoped BigOperators
namespace ErdosMultiplicity
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

noncomputable def earlyBad (T L a P H : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (Finset.range T).filter fun y =>
    y ≡ a [MOD L] ∧ ∃ j∈Finset.range H, ∃ p∈T.primeFactors,
      P<p ∧ p∉s ∧ p^2∣T ∧ p^2∣y+T-(j+1)

theorem early_bad_bound (T L a P H : ℕ) (s : Finset ℕ) (hL : 0<L) (hLT : L∣T)
    (hP : 0<P) (hHT : H≤T)
    (hLsup : ∀ p : ℕ, p.Prime → P < p → p ∉ s → ¬ p ∣ L) :
    ((earlyBad T L a P H s).card:ℝ) ≤ ((T:ℝ)/L)*(H:ℝ)/P := by
  let V := T.primeFactors.filter fun p => P<p ∧ p∉s ∧ p^2∣T
  let B (j p : ℕ) := (Finset.range T).filter fun y => y ≡ a [MOD L] ∧ y ≡ j+1 [MOD p^2]
  let S := (Finset.range H).biUnion (fun j=>V.biUnion (B j))
  have hs : earlyBad T L a P H s ⊆ S := by
    intro y hy
    obtain ⟨hyT,hyL,j,hj,p,hp,hPp,hps,hpT,hd⟩ := Finset.mem_filter.mp hy
    have hjT : j+1≤T := (Finset.mem_range.mp hj).trans_le hHT
    have h1 := (Nat.modEq_iff_dvd' (show j+1≤y+T by omega)).mpr hd
    have h2 := (Nat.ModEq.refl y).add (Nat.modEq_zero_iff_dvd.mpr hpT)
    simp only [Nat.add_zero] at h2
    have h3 := (h1.trans h2).symm
    exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_biUnion.mpr
      ⟨p,Finset.mem_filter.mpr ⟨hp,hPp,hps,hpT⟩,Finset.mem_filter.mpr ⟨hyT,hyL,h3⟩⟩⟩
  have HpCount (j p : ℕ) (hp : p∈V) : ((B j p).card:ℝ) ≤ ((T:ℝ)/L)/(p:ℝ)^2 := by
    obtain ⟨hpt,hPp,hps,hpT⟩ := Finset.mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpt
    have hc : Nat.Coprime L (p^2) := ((hpr.coprime_iff_not_dvd.mpr (hLsup p hpr hPp hps)).symm).pow_right _
    have hl := hc.lcm_eq_mul
    have hv := Nat.lcm_dvd hLT hpT
    have hb := two_residue_card_le T L (p^2) a (j+1) hL (Nat.pow_pos hpr.pos) hv
    have hbc : ((B j p).card:ℝ)≤((T/(L.lcm (p^2)):ℕ):ℝ) := by exact_mod_cast hb
    refine hbc.trans_eq ?_
    have hpr0 : (0:ℝ)<p := by exact_mod_cast hpr.pos
    have hL0 : (0:ℝ)<L := by exact_mod_cast hL
    have E := Nat.div_mul_cancel hv
    have Eb : ((T/L.lcm (p^2):ℕ):ℝ)*(L:ℝ)*(p:ℝ)^2=T := by
      rw [mul_assoc,←Nat.cast_pow,←Nat.cast_mul,←hl]
      exact_mod_cast E
    apply (eq_div_iff (by positivity : (p:ℝ)^2≠0)).mpr
    apply (eq_div_iff hL0.ne').mpr
    simpa [mul_assoc,mul_left_comm,mul_comm] using Eb
  have hS (j : ℕ) : ((V.biUnion (B j)).card:ℝ)≤((T:ℝ)/L)/P := by
    calc
      _ ≤ ∑ p∈V, ((B j p).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ p∈V, ((T:ℝ)/L)/(p:ℝ)^2 := Finset.sum_le_sum (HpCount j)
      _ ≤ _ := by
        simp_rw [div_eq_mul_inv]
        rw [←Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa [one_div] using finite_square_tail P hP V (fun p hp=> (Finset.mem_filter.mp hp).2.1)
  calc
    _ ≤ (S.card:ℝ) := by exact_mod_cast Finset.card_le_card hs
    _ ≤ ∑ j∈Finset.range H, ((V.biUnion (B j)).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _j∈Finset.range H, ((T:ℝ)/L)/P := Finset.sum_le_sum (fun j _=>hS j)
    _ = _ := by simp [nsmul_eq_mul];ring

#print axioms early_bad_bound
end ErdosMultiplicity
