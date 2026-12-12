import Leopoldt

namespace EisensteinCongruence

def P : ℕ := 331914313984493
def exceptionalWeight : ℕ := (P-1)/2

theorem exceptionalWeight_pos : 0 < exceptionalWeight := by norm_num [exceptionalWeight,P]
theorem exceptionalWeight_even : Even exceptionalWeight :=
  ⟨82978578496123,by norm_num [exceptionalWeight,P]⟩
theorem exceptionalWeight_lt : exceptionalWeight < P := by norm_num [exceptionalWeight,P]

theorem exceptional_weight_ord : padicValNat P exceptionalWeight = 0 := by
  apply padicValNat.eq_zero_of_not_dvd
  intro h
  exact (not_le_of_gt exceptionalWeight_lt) (Nat.le_of_dvd exceptionalWeight_pos h)

theorem exceptional_small_weight_integral {F G : Type*} [Field F] (V : Valuation F)
    {N : G → F} {Z : ℕ → F} {ρ logu : F} {b : ℤ}
    (DR : DRCongruences V N Z)
    (CI : CyclotomicInputs V N Z ρ logu b exceptionalWeight (fun k => padicValNat P k))
    (hr : 0 ≤ V.val ρ) : 0 ≤ V.val (Z exceptionalWeight) := by
  obtain ⟨c,hc⟩ := CI.scalar (b+padicValNat P exceptionalWeight)
  have he := inside_tame_close V DR CI.wild c ρ logu hc
    exceptionalWeight_pos exceptionalWeight_even CI.weights CI.weights_even_positive
    (CI.norm_difference _ exceptionalWeight_pos exceptionalWeight_even dvd_rfl)
    CI.residue_interpolation
  have H := effective_pole V
    (CI.wild_valuation _ exceptionalWeight_pos dvd_rfl) he
  have Hρ := V.mul ρ logu
  rw [CI.log_valuation] at Hρ
  have cmp : ((b:ℤ):WithTop ℤ) ≤ V.val (ρ*logu) := by
    rw [Hρ, add_comm]
    exact le_add_of_nonneg_right hr
  rwa [exceptional_weight_ord, Nat.cast_zero, add_zero, if_neg (not_lt_of_ge cmp)] at H

theorem exceptional_minimum_from_exact_order {m : ℕ} (hm : 0 < m)
    (prime : P.Prime) {F G ι : Type*} [Field F] (V : Valuation F)
    {N : G → F} {Z : ℕ → F} {ρ logu : F} {b : ℤ}
    {raw normalized : ℕ → ι → F} {const : ℕ → F}
    (DR : DRCongruences V N Z)
    (CI : CyclotomicInputs V N Z ρ logu b exceptionalWeight (fun k => padicValNat P k))
    (C : CoefficientInputs V Z raw normalized const) (hr : V.val ρ=0) :
    IsLeast {k : ℕ | 0 < k ∧ Even k ∧ ∀ i, ((m:ℤ):WithTop ℤ) ≤ V.val (normalized k i)}
      (exceptionalWeight * P^m) := by
  have cop : exceptionalWeight.Coprime P := tame_coprime prime
    (by exact ⟨2,by norm_num [exceptionalWeight,P]⟩)
  have least := minimal_unrestricted_weight exceptionalWeight_pos prime cop (m:ℤ)
  simp only [Int.toNat_natCast] at least
  have H (k : ℕ) (hk : 0 < k) (ek : Even k) :
      (∀ i, ((m:ℤ):WithTop ℤ) ≤ V.val (normalized k i)) ↔
      exceptionalWeight ∣ k ∧ (m:ℤ) ≤ (padicValNat P k:ℤ) := by
    rw [hilbert_eisenstein_criterion V DR CI C hk ek (by exact_mod_cast hm)]
    rw [hr,zero_add,WithTop.coe_le_coe]
  refine ⟨?_,?_⟩
  · have L := least.1
    have e := exceptionalWeight_even.mul_right (P^m)
    exact ⟨L.1,e,(H _ L.1 e).mpr L.2⟩
  · intro k hk
    exact least.2 ⟨hk.1,(H _ hk.1 hk.2.1).mp hk.2.2⟩

#print axioms exceptional_minimum_from_exact_order
#print axioms exceptional_small_weight_integral
end EisensteinCongruence
