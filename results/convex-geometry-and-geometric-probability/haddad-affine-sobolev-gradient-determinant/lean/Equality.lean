import Endpoint

noncomputable section
open MeasureTheory Set Filter Matrix
open scoped BigOperators ENNReal NNReal Topology
namespace Haddad
variable {n : ℕ}
lemma algebra_eq (n : ℕ) (hn : 0 < n) {p V D B : ℝ} (hp : 0 < p) (hV : 0 < V) (hD : 0 ≤ D)
    (hB : 0 < B) (h : V * D^(1/p) = B) :
    ((n:ℝ)*V)^(-(1/(n:ℝ))) = ((n:ℝ)*B)^(-(1/(n:ℝ))) * D^(1/((n:ℝ)*p)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hD' : 0 < D := by
    by_contra! hle
    have hz : D=0 := le_antisymm hle hD
    rw [hz, Real.zero_rpow (by positivity : (1/p:ℝ) ≠ 0), mul_zero] at h
    linarith
  let r : ℝ := 1/(n:ℝ)
  have hpow : (1/p)*r = 1/((n:ℝ)*p) := by
    dsimp [r]; field_simp <;> ring
  have hx : (n:ℝ)*B = ((n:ℝ)*V) * D^(1/p) := by rw [← h]; ring
  rw [hx, Real.mul_rpow (by positivity : 0 ≤ (n:ℝ)*V) (Real.rpow_nonneg hD _)]
  change ((n:ℝ)*V)^(-r) = (((n:ℝ)*V)^(-r) * (D^(1/p))^(-r)) * D^(1/((n:ℝ)*p))
  rw [Real.rpow_neg (Real.rpow_nonneg hD _), ← Real.rpow_mul hD, hpow, mul_assoc,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hD' _).ne', mul_one]

lemma p2_product_eq (ballFormula : BallFormula n) (lew : LewisChange n)
    (g : V n → V n) (hgm : Measurable g) (hgi : Integrable (weight g 2) volume)
    (hspan : ∀ a ≠ 0, 0 < GQ volume g 2 a) :
    GKV volume g 2 * GD volume g 2 ^ (1/2:ℝ) = volp n 2 * factor n 2 := by
  obtain ⟨A,hA,hiso⟩ := lew g 2 (by norm_num) hgm hgi hspan
  let ν := rep volume (AG A g) 2
  have hw := weight_AG_integrable volume hgm (by norm_num : (0:ℝ)≤2) hgi A
  haveI : IsFiniteMeasure ν := rep_finite volume _ _ hw
  have hu : UnitMeasure ν := rep_unit volume _ _ (AG_measurable A hgm) (by norm_num)
  have hi : Isotropic ν := isotropic_rep volume _ _ (AG_measurable A hgm) (by norm_num) hiso
  have hv := KV_iso_two ballFormula ν hu hi
  have hd := second_moment hu hi
  have h : KV ν 2 * D ν 2 ^ (1/2:ℝ) = volp n 2 * factor n 2 := by rw [hv,hd]; simp [factor]
  rw [show KV ν 2 = GKV volume (AG A g) 2 from rep_KV volume _ _ (AG_measurable A hgm) (by norm_num),
      show D ν 2 = GD volume (AG A g) 2 from rep_D volume _ _ (AG_measurable A hgm) (by norm_num) hw,
      invariance volume g (by norm_num : (0:ℝ)<2) A hA] at h
  exact h

lemma p2_equality (ballFormula : BallFormula n) (lew : LewisChange n) (polar : PolarFormula n)
    (acl : NoFlatDirections n) (hn : 2 ≤ n) {f : V n → ℝ} {g : V n → V n}
    (hf : Sobolev 2 f g) (hnz : NZ f) :
    SI g 2 ^ (-(1/(n:ℝ))) = coefficient n 2 * GD volume g 2 ^ (1/((n:ℝ)*2)) := by
  have hs := gradient_spans acl (by norm_num : (1:ℝ)≤2) hf hnz
  have hprod := p2_product_eq ballFormula lew g hf.gm hf.gi hs
  have ⟨hk,hsi⟩ := polar g 2 (by norm_num) hf.gm hf.gi hs
  rw [hsi]; simp only [coefficient, show (2:ℝ)≠1 by norm_num, if_false,constantP,mul_assoc (n:ℝ)]
  exact algebra_eq n (by omega) (by norm_num) hk (GD_nonneg _ _ _)
    (mul_pos (volp_pos n (by norm_num)) (factor_pos (by omega) (by norm_num))) hprod
end Haddad
