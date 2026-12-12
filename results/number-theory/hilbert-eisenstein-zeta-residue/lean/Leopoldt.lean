import Weights

namespace EisensteinCongruence

variable {F G ι : Type*} [Field F]

theorem exists_congruence_iff_residue (V : Valuation F) {N : G → F} {Z : ℕ → F}
    {ρ logu : F} {b : ℤ} {D p : ℕ}
    {raw normalized : ℕ → ι → F} {const : ℕ → F}
    (DR : DRCongruences V N Z)
    (CI : CyclotomicInputs V N Z ρ logu b D (fun k => padicValNat p k))
    (C : CoefficientInputs V Z raw normalized const)
    (hD : 0 < D) (eD : Even D) (cop : D.Coprime p) (hp : p.Prime)
    {m : ℤ} (hm : 0 < m) (minWeight : ℕ) :
    (∃ k : ℕ, minWeight ≤ k ∧ 0 < k ∧ Even k ∧
        ∀ i, (m:WithTop ℤ) ≤ V.val (normalized k i)) ↔ ρ ≠ 0 := by
  constructor
  · rintro ⟨k,_,hk,ek,H⟩ hzero
    exact no_congruence_of_zero_residue V DR CI C hk ek hm hzero H
  · intro hn
    obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp (finite_value V hn)
    let L := D*p^((m+r).toNat)
    let k := L*(minWeight+1)
    have hL : 0 < L := Nat.mul_pos hD (pow_pos hp.pos _)
    have hk : 0 < k := Nat.mul_pos hL (Nat.succ_pos _)
    have hmul : L ∣ k := dvd_mul_right _ _
    have htrim : minWeight ≤ k := by
      have ha : 1 ≤ L := hL
      have H := Nat.mul_le_mul_right (minWeight+1) ha
      simpa [k] using (show minWeight ≤ 1*(minWeight+1) by omega).trans H
    have hrs : m+r ≤ (padicValNat p k : ℤ) :=
      ((weights_are_multiples hp hk cop (m+r)).mpr hmul).2
    have ddk : D ∣ k := ((weights_are_multiples hp hk cop (m+r)).mpr hmul).1
    have ek : Even k := (eD.mul_right _).mul_right _
    refine ⟨k,htrim,hk,ek,(hilbert_eisenstein_criterion V DR CI C hk ek hm).mpr ⟨ddk,?_⟩⟩
    rw [← hr,← WithTop.coe_add,WithTop.coe_le_coe]
    linarith

theorem exception_valuation {h logU r coeff : ℚ}
    (hh : h=0) (hlog : logU=coeff+1/2)
    (reg : r=h+logU-1/2-1) : r=coeff-1 := by linarith

theorem exception_weight_not_congruent {ρv k m : ℤ} (vr : 0 ≤ ρv)
    (vk : k=0) (hm : 0 < m) : ¬ ρv+m ≤ k := by linarith

#print axioms exists_congruence_iff_residue
end EisensteinCongruence
