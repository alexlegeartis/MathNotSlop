import Sobolev
noncomputable section
open MeasureTheory Set Filter Matrix
open scoped BigOperators ENNReal NNReal Topology
namespace Haddad
variable {n : ℕ}
lemma endpoint_half (g : V n → V n) :
    (∫ x, ((1/2:ℝ)*GQ volume g 1 x)^(-(n:ℝ)) ∂sigma n) = (2:ℝ)^n * SI g 1 := by
  have hconst : (1/2:ℝ)^(-(n:ℝ)) = (2:ℝ)^n := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow, inv_inv]
  simp_rw [Real.mul_rpow (by norm_num : 0 ≤ (1/2:ℝ)) (GQ_nonneg _ _ _), hconst, integral_const_mul]
  unfold SI; simp
lemma endpoint_conversion (hn : 0 < n) (g : V n → V n)
    (h : ((1/(n:ℝ)) * (∫ x, ((1/2:ℝ)*GQ volume g 1 x)^(-(n:ℝ)) ∂sigma n))^(-(1/(n:ℝ))) ≥
      ((1/((kappa n)^2 * n.factorial)) * GD volume g 1)^(1/(n:ℝ))) :
    SI g 1 ^ (-(1/(n:ℝ))) ≥ endpointC n * GD volume g 1 ^ (1/((n:ℝ)*1)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let r := 1/(n:ℝ)
  let A := (2:ℝ)^n/(n:ℝ)
  let H := (kappa n)^2 * n.factorial
  have hA : 0 < A := by dsimp [A]; positivity
  have hH : 0 < H := by unfold H kappa; positivity [volp_pos n (by norm_num : (0:ℝ)<2), Nat.factorial_pos n]
  have hSI : 0 ≤ SI g 1 := integral_nonneg fun x => Real.rpow_nonneg (GQ_nonneg _ _ _) _
  have hGD : 0 ≤ GD volume g 1 := GD_nonneg _ _ _
  rw [endpoint_half g] at h
  have hL : (1/(n:ℝ)) * ((2:ℝ)^n * SI g 1) = A * SI g 1 := by dsimp [A]; ring
  rw [hL] at h
  change (A*SI g 1)^(-r) ≥ ((1/H)*GD volume g 1)^r at h
  rw [Real.mul_rpow hA.le hSI, Real.mul_rpow (by positivity : 0 ≤ 1/H) hGD, one_div, Real.inv_rpow hH.le, ← Real.rpow_neg hH.le] at h
  have hc : endpointC n = (H/A)^(-r) := by
    unfold endpointC
    congr 1
    dsimp [A,H]; field_simp <;> ring
  rw [hc, Real.div_rpow hH.le hA.le]
  simp only [mul_one]
  change SI g 1 ^ (-r) ≥ H ^ (-r) / A ^ (-r) * GD volume g 1 ^ r
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hA _)).2
  simpa [mul_comm] using h

lemma original_answer (had : HadamardBound n) (ball : BallVolume n) (lew : LewisChange n)
    (polar : PolarFormula n) (acl : NoFlatDirections n) (endpoint : Haddad28 n)
    (hn : 2 ≤ n) {p : ℝ} (hp : 1 ≤ p) {f : V n → ℝ} {g : V n → V n}
    (hf : Sobolev p f g) (hnz : NZ f) :
    0 < coefficient n p ∧ SI g p ^ (-(1/(n:ℝ))) ≥ coefficient n p * GD volume g p ^ (1/((n:ℝ)*p)) := by
  have hn0 : 0<n := by omega
  by_cases he : p=1
  · subst p; simp only [coefficient, if_pos rfl]
    exact ⟨endpointC_pos hn0, endpoint_conversion hn0 g (endpoint f g hf hnz)⟩
  · have hp' : 1 < p := lt_of_le_of_ne hp (Ne.symm he)
    simp only [coefficient, if_neg he]
    exact ⟨constantP_pos hn0 (by linarith), gradient_p_gt_one had ball lew polar acl hn0 hp' hf hnz⟩
end Haddad
