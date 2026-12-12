import WeightsSequence

namespace EisensteinCongruence

open Filter

variable {F G : Type*} [Field F]

/-- Constructor using the exact weight sequence and the local norm comparison separately. -/
noncomputable def standard_cyclotomic (V : Valuation F) (N : G → F) (Z : ℕ → F)
    (ρ logu : F) (b : ℤ) {p D : ℕ} (p1 : 1 < p) (e : Even (p-1))
    (Dmul : D ∣ p-1) (g : G) (vP : V.val (p:F)=(1:WithTop ℤ))
    (vi : 0 ≤ V.val ((p-1:ℕ):F))
    (natVal : ∀ k : ℕ, 0 < k → V.val (k:F)=((padicValNat p k:ℤ):WithTop ℤ))
    (tame_unit : ∀ k, ¬ D ∣ k → ∃ g, V.val (1-N g^k)=0)
    (wild_val : ∀ k, 0 < k → D ∣ k →
      V.val (1-N g^k) = ((b+(padicValNat p k:ℤ):ℤ):WithTop ℤ))
    (log_val : V.val logu = (b:WithTop ℤ))
    (scalar : ∀ e : ℤ, ∃ c : F, V.val c = ((-e:ℤ):WithTop ℤ))
    (wild_LTE : ∀ k l, D ∣ k → D ∣ l → 0 < k →
      ((padicValNat p k:ℤ):WithTop ℤ) ≤ V.val ((k:F)-(l:F)) →
      ∀ x, ((b+(padicValNat p k:ℤ):ℤ):WithTop ℤ) ≤
        V.val (N x^(k-1)-N x^(l-1)))
    (interpolation : ∀ C : ℤ, ∀ᶠ n in atTop,
      (C:WithTop ℤ) ≤ V.val (((1-N g^(weightSeq p n))*Z (weightSeq p n))-ρ*logu)) :
    CyclotomicInputs V N Z ρ logu b D (fun k => padicValNat p k) where
  wild := g
  tame_unit := tame_unit
  wild_valuation := wild_val
  log_valuation := log_val
  scalar := scalar
  weights := weightSeq p
  weights_even_positive := weightSeq_even_pos p1 e
  norm_difference := fun k hk _ hD => weightSeq_norm_difference V b _
    vP vi (natVal k hk) Dmul hD (fun l hl hv => wild_LTE k l hD hl hk hv)
  residue_interpolation := interpolation

#print axioms standard_cyclotomic
end EisensteinCongruence
