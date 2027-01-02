import WeightedMain
import Questions
namespace Qi
open MeasureTheory Set Filter
open scoped ENNReal Topology
variable {p f : ℝ→ℝ} {a b x y B : ℝ} (hp : Integrable p) (hn : ∀u,0≤p u)
    (hf : Measurable f) (hfp : ∀u,0<f u) (hb : ∀u, |Real.log (f u)|≤B)
include hp hn hf hfp hb
lemma literal_mom (hxy : x≤y) (k : ℕ) (t : ℝ) :
    mom (Real.log ∘ f) (weight p x y) k t =
      ∫u in x..y,p u * ((Real.log (f u))^k * f u^t) := by
  unfold mom
  rw [weight_int hp hn hxy]
  apply intervalIntegral.integral_congr
  intro u hu
  simp only [Function.comp_apply, Real.rpow_def_of_pos (hfp u)]
  congr 3 <;> ring
lemma literal_mean_formula (hxy : x<y) (hm : 0<dm p (Real.log ∘ f) 0 x y) {r s : ℝ} (hrs : s≠r) :
    weightedMean (Real.log ∘ f) (weight p x y) r s =
      ((∫u in x..y,p u*f u^s)/(∫u in x..y,p u*f u^r))^(1/(s-r)) := by
  letI := weight_finite hp hn x y
  have H : Full (Real.log ∘ f) (weight p x y) :=
    bounded_full (B:=B) (Real.measurable_log.comp hf) (Eventually.of_forall hb)
  rw [mean_formula H (weight_ne hp hn hxy.le hm) r s hrs,literal_mom hp hn hf hfp hb hxy.le,
    literal_mom hp hn hf hfp hb hxy.le]
  simp
lemma literal_mean_diagonal (t : ℝ) (hxy : x≤y) :
    weightedMean (Real.log ∘ f) (weight p x y) t t =
      Real.exp ((∫u in x..y,p u*(Real.log (f u)*f u^t))/(∫u in x..y,p u*f u^t)) := by
  have D : logMean (Real.log ∘ f) (weight p x y) t t = mean (Real.log ∘ f) (weight p x y) t := by
    unfold logMean
    simp only [show ∀ v:ℝ,(1-v)*t+v*t=t from fun v=>by ring]
    simp
  rw [weightedMean,D,mean,rat,literal_mom hp hn hf hfp hb hxy,
    literal_mom hp hn hf hfp hb hxy]
  simp
lemma log_weighted_mean (z : ℝ→ℝ) (ν : Measure ℝ) (r s : ℝ) :
    Real.log (weightedMean z ν r s) = logMean z ν r s := Real.log_exp _
end Qi
