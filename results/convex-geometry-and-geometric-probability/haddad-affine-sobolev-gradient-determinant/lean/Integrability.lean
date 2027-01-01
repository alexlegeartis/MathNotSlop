import Sobolev

noncomputable section
open MeasureTheory Set Filter Matrix
open scoped BigOperators ENNReal NNReal Topology
namespace Haddad
variable {n : ℕ}

-- All determinant integrals in the question are genuine finite integrals,
-- not merely a totalized Bochner integral of a possibly nonintegrable function.
lemma GD_integrable (had : HadamardBound n) {p : ℝ} (hp : 0≤p)
    {g : V n→V n} (hg : Measurable g) (hw : Integrable (weight g p) volume) :
    Integrable (fun v : Fin n→V n => detAbs (fun j => g (v j)) ^ p)
      (Measure.pi (fun _ : Fin n => (volume : Measure (V n)))) := by
  have hm : Measurable (fun v : Fin n→V n => detAbs (fun j => g (v j)) ^ p) :=
    (((Real.continuous_rpow_const hp).comp continuous_detAbs).measurable.comp
      (measurable_pi_lambda _ fun j => hg.comp (measurable_pi_apply j)))
  have hi := Integrable.fintype_prod (fun _ : Fin n => hw)
  refine hi.mono' hm.aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (detAbs_nonneg _) _)]
  calc
    _ ≤ (∏ j : Fin n, radius (g (v j))) ^ p :=
      Real.rpow_le_rpow (detAbs_nonneg _) (had _) hp
    _ = _ := by
      unfold weight
      rw [Real.finsetProd_rpow Finset.univ _ (fun j _ => radius_nonneg _) p]

lemma genuine_integrals (had : HadamardBound n) (polar : PolarFormula n) (acl : NoFlatDirections n)
    (hn : 2≤n) {p : ℝ} (hp : 1≤p) {f : V n→ℝ} {g : V n→V n}
    (hf : Sobolev p f g) (hnz : NZ f) :
    (∀ x, Integrable (fun u => |dotProduct x (g u)| ^ p) volume) ∧
    Integrable (fun v : Fin n→V n => detAbs (fun j => g (v j)) ^ p)
      (Measure.pi (fun _ : Fin n => (volume : Measure (V n)))) ∧
    Integrable (fun x => (GQ volume g p x)^(-(n:ℝ)/p)) (sigma n) ∧ 0 < SI g p := by
  have ⟨hk,hs⟩ := polar g p hp hf.gm hf.gi (gradient_spans acl hp hf hnz)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hpos : 0 < SI g p := by rw [hs]; exact mul_pos hn' hk
  refine ⟨GQ_integrable g p hf.gm (by linarith) hf.gi,
    GD_integrable had (by linarith) hf.gm hf.gi,?_ ,hpos⟩
  apply Integrable.of_integral_ne_zero
  exact hpos.ne'

end Haddad
