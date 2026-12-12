import Val

namespace EisensteinCongruence

open Filter

variable {F G : Type*} [Field F]

theorem val_shift_up {v : WithTop ℤ} {b : ℤ} :
    (0:WithTop ℤ) ≤ ((-b:ℤ):WithTop ℤ)+v ↔ (b:WithTop ℤ) ≤ v := by
  cases v with
  | top => simp
  | coe r =>
    rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe, WithTop.coe_le_coe]
    constructor <;> intro H <;> linarith

/-- Only the constant-function one- and two-weight instances of Deligne–Ribet. -/
structure DRCongruences (V : Valuation F) (N : G → F) (Z : ℕ → F) where
  single : ∀ g k, 0 < k → Even k → 0 ≤ V.val ((1-N g^k)*Z k)
  pair : ∀ (g : G) (k l : ℕ) (c : F),
    0 < k → Even k → 0 < l → Even l →
    (∀ x, 0 ≤ V.val (c*(N x^(k-1)-N x^(l-1)))) →
    0 ≤ V.val (c*(((1-N g^k)*Z k)-((1-N g^l)*Z l)))

theorem outside_tame_integral (V : Valuation F) {N : G → F} {Z : ℕ → F}
    (DR : DRCongruences V N Z) {k : ℕ} (hk : 0 < k) (ek : Even k)
    (test : ∃ g, V.val (1-N g^k)=0) :
    0 ≤ V.val (Z k) := by
  obtain ⟨g,hg⟩ := test
  simpa only [V.mul,hg,zero_add] using DR.single g k hk ek

theorem difference_integral (V : Valuation F) {N : G → F} {Z : ℕ → F}
    (DR : DRCongruences V N Z) (g : G) {k l : ℕ} {e : ℤ} (c : F)
    (vc : V.val c = ((-e:ℤ):WithTop ℤ))
    (hk : 0 < k) (ek : Even k) (hl : 0 < l) (el : Even l)
    (normDifference : ∀ x, (e:WithTop ℤ) ≤ V.val (N x^(k-1)-N x^(l-1))) :
    (e:WithTop ℤ) ≤ V.val (((1-N g^k)*Z k)-((1-N g^l)*Z l)) := by
  have H := DR.pair g k l c hk ek hl el (fun x => by
    rw [V.mul,vc]
    exact (val_shift_up (b:=e)).mpr (normDifference x))
  rw [V.mul,vc] at H
  exact (val_shift_up (b:=e)).mp H

/-- Pass to the residue from an interpolating sequence at positive weights. -/
theorem inside_tame_close (V : Valuation F) {N : G → F} {Z : ℕ → F}
    (DR : DRCongruences V N Z) (g : G) {k : ℕ} {e : ℤ} (c ρ logu : F)
    (vc : V.val c = ((-e:ℤ):WithTop ℤ))
    (hk : 0 < k) (ek : Even k) (weights : ℕ → ℕ)
    (hw : ∀ n, 0 < weights n ∧ Even (weights n))
    (normDifference : ∀ᶠ n in atTop, ∀ x,
      (e:WithTop ℤ) ≤ V.val (N x^(k-1)-N x^((weights n)-1)))
    (interpolation : ∀ C : ℤ, ∀ᶠ n in atTop,
      (C:WithTop ℤ) ≤ V.val (((1-N g^(weights n))*Z (weights n))-ρ*logu)) :
    (e:WithTop ℤ) ≤ V.val (((1-N g^k)*Z k)-ρ*logu) := by
  apply limit_value_bound V (fun n => (1-N g^(weights n))*Z (weights n)) _ interpolation
  filter_upwards [normDifference] with n H
  exact difference_integral V DR g c vc hk ek (hw n).1 (hw n).2 H

#print axioms inside_tame_close
end EisensteinCongruence
