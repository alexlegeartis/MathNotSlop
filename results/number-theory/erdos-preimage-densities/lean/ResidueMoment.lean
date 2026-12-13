import CutMoment
import Mathlib.Data.Nat.ModEq

open scoped BigOperators
namespace ErdosMultiplicity
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

theorem modEq_lcm_of_two {a b d m : ℕ} (h₁ : a ≡ b [MOD d]) (h₂ : a ≡ b [MOD m]) :
    a ≡ b [MOD d.lcm m] := by
  rcases le_total a b with h | h
  · exact (Nat.modEq_iff_dvd' h).mpr (Nat.lcm_dvd
      ((Nat.modEq_iff_dvd' h).mp h₁) ((Nat.modEq_iff_dvd' h).mp h₂))
  · exact ((Nat.modEq_iff_dvd' h).mpr (Nat.lcm_dvd
      ((Nat.modEq_iff_dvd' h).mp h₁.symm) ((Nat.modEq_iff_dvd' h).mp h₂.symm))).symm

theorem two_residue_card_le (T L d a j : ℕ) (hL : 0<L) (hd : 0<d) (hLcm : (L.lcm d)∣T) :
    ((Finset.range T).filter fun y => y ≡ a [MOD L] ∧ y ≡ j [MOD d]).card ≤ T/(L.lcm d) := by
  let m := L.lcm d
  let U := (Finset.range T).filter fun y => y ≡ a [MOD L] ∧ y ≡ j [MOD d]
  have hm : 0<m := Nat.lcm_pos hL hd
  calc
    U.card ≤ (Finset.range (T/m)).card := by
      apply Finset.card_le_card_of_injOn (fun y=>y/m)
      · intro x hx
        have hxt := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
        apply Finset.mem_range.mpr
        exact (Nat.div_lt_iff_lt_mul hm).mpr
          (by rwa [Nat.div_mul_cancel hLcm])
      · intro x hx y hy hxy
        have h₁ := (Finset.mem_filter.mp hx).2
        have h₂ := (Finset.mem_filter.mp hy).2
        have h₃ := modEq_lcm_of_two (h₁.1.trans h₂.1.symm) (h₁.2.trans h₂.2.symm)
        change x/m=y/m at hxy
        change x%m=y%m at h₃
        rw [←Nat.mod_add_div x m,←Nat.mod_add_div y m,hxy,h₃]
    _ = _ := Finset.card_range _

theorem residue_incompatibility {y a j L d : ℕ}
    (ha : y ≡ a [MOD L]) (hj : y ≡ j [MOD d]) :
    a ≡ j [MOD L.gcd d] :=
  ((ha.of_dvd (Nat.gcd_dvd_left _ _)).symm).trans (hj.of_dvd (Nat.gcd_dvd_right _ _))

theorem conditional_cut_moment_finite (D L a j : ℕ) (hL : 0<L) (hLT : L∣D.factorial)
    (hj : j≤D.factorial) :
    let T := D.factorial
    let U := (Finset.range T).filter fun y => y ≡ a [MOD L]
    let B := (Finset.range (T+1)).filter (fun d => Powerful d ∧ d∣T ∧ a ≡ j [MOD L.gcd d])
    (∑ y∈U, divisorProfile D (y+T-j)^2) ≤
      ∑ d∈B, momentWeight d d * (T / (L.lcm d)) := by
  let T := D.factorial
  let U := (Finset.range T).filter fun y => y ≡ a [MOD L]
  let B := (Finset.range (T+1)).filter (fun d => Powerful d ∧ d∣T ∧ a ≡ j [MOD L.gcd d])
  let E (y : ℕ) := (Finset.range (T+1)).filter (fun d => Powerful d ∧ d∣T ∧ d∣y+T-j)
  let hit (y d : ℕ) := y ≡ j [MOD d]
  have hdiv {d y : ℕ} (h : d∣T) : d∣y+T-j ↔ hit y d := by
    have H := Nat.modEq_iff_dvd' (n := d) (show j≤y+T by omega)
    have hT := Nat.modEq_zero_iff_dvd.mpr h
    have h0 := (Nat.ModEq.refl y).add hT
    rw [Nat.add_zero] at h0
    exact ⟨fun h => (H.mpr h |>.trans h0).symm,fun h => H.mp (h.symm.trans h0.symm)⟩
  have he {y : ℕ} (hy : y∈U) : E y = B.filter (hit y) := by
    have ha := (Finset.mem_filter.mp hy).2
    ext d
    constructor
    · intro hd
      obtain ⟨h0,hp,hT,hn⟩ := Finset.mem_filter.mp hd
      have hh := (hdiv hT).mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h0,hp,hT,residue_incompatibility ha hh⟩,hh⟩
    · intro hd
      obtain ⟨hb,hh⟩ := Finset.mem_filter.mp hd
      obtain ⟨h0,hp,hT,_⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨h0,hp,hT,(hdiv hT).mpr hh⟩
  change (∑ y∈U, divisorProfile D (y+T-j)^2) ≤ _
  calc
    _ ≤ ∑ y∈U, ∑ d∈E y, momentWeight d d :=
      Finset.sum_le_sum (fun y _ => cut_second_moment_bound D (y+T-j))
    _ = ∑ y∈U, ∑ d∈B, if hit y d then momentWeight d d else 0 := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [he hy,Finset.sum_filter]
    _ = ∑ d∈B, ∑ y∈U, if hit y d then momentWeight d d else 0 := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨_,hp,hT,_⟩ := Finset.mem_filter.mp hd
      have eq : U.filter (fun y => hit y d) =
          (Finset.range T).filter (fun y => y ≡ a [MOD L] ∧ y ≡ j [MOD d]) := by
        ext y
        simp only [U,Finset.mem_filter,hit,and_assoc]
      rw [←Finset.sum_filter,eq,Finset.sum_const,nsmul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left _ (two_residue_card_le T L d a j hL (powerful_pos hp) (Nat.lcm_dvd hLT hT))

#print axioms conditional_cut_moment_finite
end ErdosMultiplicity
