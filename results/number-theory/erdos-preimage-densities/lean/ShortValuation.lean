import PositiveLate
import Mathlib.Data.Nat.PrimeFin

open scoped BigOperators
namespace ErdosMultiplicity
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

theorem eq_factorization_of_add_zero_mod {p b n j : ℕ} (hp : p.Prime)
    (hn : 0<n) (hj : 0<j) (hdiv : p^b∣n+j)
    (hb : j.factorization p<b) :
    n.factorization p=j.factorization p := by
  let v := j.factorization p
  have H (k : ℕ) (hk : k≤b) : p^k∣n ↔ p^k∣j := by
    have H' := (pow_dvd_pow p hk).trans hdiv
    exact ⟨fun h => (Nat.dvd_add_iff_right h).mpr H',fun h => (Nat.dvd_add_iff_left h).mpr H'⟩
  have h₁ := H v (by exact Nat.le_of_lt hb)
  have h₂ := H (v+1) hb
  rw [hp.pow_dvd_iff_le_factorization hn.ne',hp.pow_dvd_iff_le_factorization hj.ne'] at h₁ h₂
  have K₁ : v≤n.factorization p := h₁.mpr le_rfl
  have K₂ : ¬v+1≤n.factorization p := fun h=>by have B := h₂.mp h; dsimp[v] at B;omega
  exact le_antisymm (by omega) K₁

theorem eq_factorization_of_mod_pow {p k n : ℕ} (hp : p.Prime) (hn : 0<n)
    (h : n ≡ p^k [MOD p^(k+1)]) : n.factorization p=k := by
  have H : p^k∣n := by
    have hd : p^k ∣ p^(k+1) := pow_dvd_pow p (by omega)
    have h' := h.of_dvd hd
    exact Nat.modEq_zero_iff_dvd.mp (h'.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have H' : ¬p^(k+1)∣n := by
    intro hd
    have K := (Nat.modEq_zero_iff_dvd.mpr hd).symm.trans h
    have K' := Nat.modEq_zero_iff_dvd.mp K.symm
    rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero _ hp.ne_zero),Nat.factorization_pow_self hp] at K'
    omega
  rw [hp.pow_dvd_iff_le_factorization hn.ne'] at H H'
  omega

theorem short_shift_add_mod {T L y a j m : ℕ} (hT : L∣T) (hj : j≤T)
    (hm : m∣L) (hy : y ≡ a [MOD L]) :
    y+T-j+j ≡ a [MOD m] := by
  rw [Nat.sub_add_cancel (by omega : j≤y+T)]
  have hw : T ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (hm.trans hT)
  simpa using (hy.of_dvd hm).add hw

theorem small_prime_short_sieve (T L y a j p H : ℕ) (hp : p.Prime) (hL : L∣T)
    (hj : 0<j) (hjH : j≤H) (hHT : H<T) (ha : p^(H+1)∣a)
    (hm : p^(H+1)∣L) (hy : y ≡ a [MOD L]) :
    (T.gcd (y+T-j)).factorization p=j.factorization p := by
  let n := y+T-j
  have hn : 0<n := by dsimp [n];omega
  have hT : 0<T := by omega
  have hmd := short_shift_add_mod hL (show j≤T by omega) hm hy
  have hdiv : p^(H+1)∣n+j :=
    Nat.modEq_zero_iff_dvd.mp (hmd.trans (Nat.modEq_zero_iff_dvd.mpr ha))
  have hb : j.factorization p<H+1 := by
    by_contra! h
    have hd := (hp.pow_dvd_iff_le_factorization hj.ne').mpr h
    have hk := Nat.le_of_dvd hj hd
    have hpow : 2^(H+1)≤p^(H+1) := Nat.pow_le_pow_left hp.two_le _
    have ht : H+1<2^(H+1) := Nat.lt_two_pow_self
    omega
  have hnJ := eq_factorization_of_add_zero_mod hp hn hj hdiv hb
  have hTpow := (hp.pow_dvd_iff_le_factorization hT.ne').mp (hm.trans hL)
  change (T.gcd n).factorization p=_
  rw [Nat.factorization_gcd hT.ne' hn.ne']
  change min (T.factorization p) (n.factorization p)=j.factorization p
  rw [hnJ,min_eq_right (by omega)]

theorem aux_prime_short_sieve (T L y a j p H h : ℕ) (hp : p.Prime) (hL : L∣T)
    (hj : 0<j) (hjH : j≤H) (hHT : H<T) (hpH : H<p)
    (hh : 0<h) (hhH : h≤H)
    (ha : a ≡ h+p^h [MOD p^(h+1)])
    (hm : p^(h+1)∣L) (hy : y ≡ a [MOD L]) :
    (T.gcd (y+T-j)).factorization p=if j=h then h else 0 := by
  let n := y+T-j
  have hn : 0<n := by dsimp[n];omega
  have hT : 0<T := by omega
  have hnn : n+j ≡ h+p^h [MOD p^(h+1)] :=
    (short_shift_add_mod hL (show j≤T by omega) hm hy).trans ha
  have hTpow := (hp.pow_dvd_iff_le_factorization hT.ne').mp (hm.trans hL)
  change (T.gcd n).factorization p=_
  rw [Nat.factorization_gcd hT.ne' hn.ne']
  change min (T.factorization p) (n.factorization p)=_
  by_cases hEq : j=h
  · have H : n+h ≡ p^h+h [MOD p^(h+1)] := by simpa [hEq,add_comm] using hnn
    have H' := eq_factorization_of_mod_pow hp hn (Nat.ModEq.add_right_cancel' h H)
    rw [if_pos hEq,H',min_eq_right (by omega)]
  · have H : ¬ p∣n := by
      intro hd
      have hhdiv : p∣p^h := by
        simpa using pow_dvd_pow p (show 1≤h by omega)
      have hd' : p∣p^(h+1) := hhdiv.trans (pow_dvd_pow p (by omega))
      have K := hnn.of_dvd hd'
      have Kn : n ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hd
      have Kh : p^h ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hhdiv
      have H1 : n+j ≡ j [MOD p] := by simpa using Kn.add (Nat.ModEq.refl j)
      have H2 : h+p^h ≡ h [MOD p] := by simpa using (Nat.ModEq.refl h).add Kh
      have H3 := H1.symm.trans (K.trans H2)
      change j%p=h%p at H3
      rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at H3
      exact hEq H3
    have HH : n.factorization p=0 := by
      by_contra ht
      apply H
      have hd := (hp.pow_dvd_iff_le_factorization hn.ne').mpr (Nat.pos_of_ne_zero ht)
      simpa using hd
    rw [if_neg hEq,HH,min_zero]

theorem uncontrolled_prime_short_sieve (T n p : ℕ) (hp : p.Prime) (hT : 0<T) (hn : 0<n)
    (hs : ¬(p^2∣T ∧ p^2∣n)) :
    max 1 ((T.gcd n).factorization p)=1 := by
  have hgc := Nat.gcd_pos_of_pos_left n hT
  have hcd : ¬p^2∣T.gcd n := fun h =>
    hs ⟨h.trans (Nat.gcd_dvd_left _ _),h.trans (Nat.gcd_dvd_right _ _)⟩
  rw [hp.pow_dvd_iff_le_factorization hgc.ne'] at hcd
  omega

#print axioms small_prime_short_sieve
#print axioms aux_prime_short_sieve
#print axioms uncontrolled_prime_short_sieve
end ErdosMultiplicity
