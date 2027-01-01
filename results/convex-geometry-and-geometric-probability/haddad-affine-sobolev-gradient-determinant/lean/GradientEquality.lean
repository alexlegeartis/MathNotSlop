import Equality

noncomputable section
open MeasureTheory Set Filter Matrix
open scoped BigOperators ENNReal NNReal Topology
namespace Haddad
variable {n : ℕ}

lemma algebra_eq_iff (n : ℕ) (hn : 0 < n) {p V D B : ℝ} (hp : 0 < p) (hV : 0 < V)
    (hD : 0 ≤ D) (hB : 0 < B) :
    ((n:ℝ)*V)^(-(1/(n:ℝ))) = ((n:ℝ)*B)^(-(1/(n:ℝ))) * D^(1/((n:ℝ)*p))
      ↔ V * D^(1/p) = B := by
  constructor
  · intro h
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hd : 0 < D := by
      by_contra! hle
      have hz : D=0 := le_antisymm hle hD
      rw [hz, Real.zero_rpow (by positivity : 1/((n:ℝ)*p) ≠ 0), mul_zero] at h
      exact (Real.rpow_pos_of_pos (mul_pos hn' hV) _).ne' h
    let B' := V * D^(1/p)
    have hB' : 0 < B' := mul_pos hV (Real.rpow_pos_of_pos hd _)
    have h' := algebra_eq n hn hp hV hD hB' (rfl : V * D^(1/p)=B')
    have hcoeff : ((n:ℝ)*B')^(-(1/(n:ℝ))) = ((n:ℝ)*B)^(-(1/(n:ℝ))) :=
      mul_right_cancel₀ (Real.rpow_pos_of_pos hd (1/((n:ℝ)*p))).ne' (h'.symm.trans h)
    have hmul := (Real.rpow_left_inj (mul_pos hn' hB').le (mul_pos hn' hB).le
      (neg_ne_zero.mpr (one_div_ne_zero hn'.ne'))).mp hcoeff
    exact mul_left_cancel₀ hn'.ne' hmul
  · exact algebra_eq n hn hp hV hD hB

-- Every actual p>2 scalar gradient, after any invertible normalization for
-- which its weighted direction measure is isotropic: original equality iff cross axes.
lemma actual_gradient_equality_iff (had : HadamardBound n) (ball : BallVolume n)
    (polar : PolarFormula n) (acl : NoFlatDirections n) (hn : 2≤n)
    {p : ℝ} (hp : 2<p) {f : V n→ℝ} {g : V n→V n}
    (hf : Sobolev p f g) (hnz : NZ f)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0)
    (hi : Isotropic (rep volume (AG A g) p)) :
    SI g p ^ (-(1/(n:ℝ))) = coefficient n p * GD volume g p ^ (1/((n:ℝ)*p))
      ↔ CrossAxes (rep volume (AG A g) p) := by
  have hn0 : 0<n := by omega
  have hp0 : 0<p := by linarith
  have hp1 : 1≤p := by linarith
  let ν := rep volume (AG A g) p
  have hw := weight_AG_integrable volume hf.gm hp0.le hf.gi A
  haveI : IsFiniteMeasure ν := rep_finite volume _ _ hw
  have hu : UnitMeasure ν := rep_unit volume _ _ (AG_measurable A hf.gm) hp0
  have hs := gradient_spans acl hp1 hf hnz
  have ⟨hk,hsi⟩ := polar g p hp1 hf.gm hf.gi hs
  have ht := normalized_eq_iff had ball ν hu hi hp
  rw [show KV ν p = GKV volume (AG A g) p from rep_KV volume _ _ (AG_measurable A hf.gm) hp0.le,
      show D ν p = GD volume (AG A g) p from rep_D volume _ _ (AG_measurable A hf.gm) hp0.le hw,
      invariance volume g hp0 A hA] at ht
  rw [hsi, coefficient, if_neg (by linarith : p≠1), constantP,mul_assoc (n:ℝ)]
  have he := algebra_eq_iff n hn0 hp0 hk (GD_nonneg volume g p)
    (mul_pos (volp_pos n hp0) (factor_pos hn0 hp0))
  rw [he]
  simpa [factor,hp.le] using ht

end Haddad
