import Potential
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Analytic.OfScalars
namespace Sakata
open Set Real MeasureTheory
noncomputable section

def kernel (a b δ σ r:ℝ) : ℝ := a*G δ r+b*G σ r
def radialPotential {n:ℕ} (K:Set (X n)) (k:ℝ→ℝ) (x:X n) : ℝ := ∫ u in K,k (Real.sqrt (sq (x-u)))
lemma radial_actual {n:ℕ} {K:Set (X n)} (hK:IsCompact K) (a b δ σ:ℝ) (x:X n) :
  radialPotential K (kernel a b δ σ) x=a*potential K δ x+b*potential K σ x := by
  have h (u:X n) (ρ:ℝ) : G ρ (Real.sqrt (sq (x-u)))=g ρ x u := by
    unfold G g; rw [Real.sq_sqrt (sq_nonneg _)]
  unfold radialPotential kernel potential
  simp_rw [h]
  rw [integral_add ((pot_integrable hK δ x).const_mul a) ((pot_integrable hK σ x).const_mul b),integral_const_mul,integral_const_mul]

lemma G_deriv {ρ:ℝ} (hρ:0<ρ) (r:ℝ) : HasDerivAt (G ρ) (-(r/ρ^2)*G ρ r) r := by
  unfold G
  have H := (((hasDerivAt_id' r).fun_pow 2).neg.div_const (2*ρ^2)).exp
  convert! H using 1 <;> try rfl
  simp
  field_simp [hρ.ne'] <;> ring
lemma kernel_deriv {δ σ:ℝ} (hd:0<δ) (hs:0<σ) (a b r:ℝ) :
  HasDerivAt (kernel a b δ σ) (-(r)*(a/δ^2*G δ r+b/σ^2*G σ r)) r := by
  unfold kernel
  have H := ((G_deriv hd r).const_mul a).fun_add ((G_deriv hs r).const_mul b)
  convert! H using 1 <;> try rfl
  ring
lemma G_strict_anti {ρ:ℝ} (hρ:0<ρ) : StrictAntiOn (G ρ) (Ioi 0) := by
  intro a ha b hb hab
  apply exp_lt_exp.mpr
  apply div_lt_div_of_pos_right _ (by positivity)
  have hap:0<a := ha
  nlinarith [mul_pos (sub_pos.mpr hab) (by linarith : 0<b+a)]
lemma kernel_strict_anti {a b δ σ:ℝ} (ha:0<a) (hb:0<b) (hd:0<δ) (hs:0<σ) :
  StrictAntiOn (kernel a b δ σ) (Ioi 0) := by
  intro r hr s hh hlt
  unfold kernel
  exact add_lt_add (mul_lt_mul_of_pos_left (G_strict_anti hd hr hh hlt) ha)
    (mul_lt_mul_of_pos_left (G_strict_anti hs hr hh hlt) hb)
lemma kernel_ratio {δ σ:ℝ} (hd:0<δ) (hs:0<σ) (a b:ℝ) {r:ℝ} (hr:0<r) :
    deriv (kernel a b δ σ) r/r = -(a/δ^2*G δ r+b/σ^2*G σ r) := by
  rw [(kernel_deriv hd hs a b r).deriv]; field_simp [hr.ne'] <;> ring
lemma kernel_ratio_strict {a b δ σ:ℝ} (ha:0<a) (hb:0<b) (hd:0<δ) (hs:0<σ) :
  StrictMonoOn (fun r=>deriv (kernel a b δ σ) r/r) (Ioi 0) := by
  intro r hr s hss hlt
  change deriv (kernel a b δ σ) r/r < deriv (kernel a b δ σ) s/s
  rw [kernel_ratio hd hs a b hr,kernel_ratio hd hs a b hss]
  exact neg_lt_neg (add_lt_add (mul_lt_mul_of_pos_left (G_strict_anti hd hr hss hlt) (by positivity))
    (mul_lt_mul_of_pos_left (G_strict_anti hs hr hss hlt) (by positivity)))
lemma G_analytic (ρ r:ℝ) : AnalyticAt ℝ (G ρ) r := by
  unfold G
  apply AnalyticAt.rexp'
  fun_prop
lemma kernel_analytic (a b δ σ:ℝ) : ∀ r,AnalyticAt ℝ (kernel a b δ σ) r := by
  intro r
  unfold kernel
  exact (analyticAt_const.mul (G_analytic δ r)).add (analyticAt_const.mul (G_analytic σ r))
lemma kernel_pos {a b:ℝ} (ha:0<a) (hb:0<b) (δ σ r:ℝ) : 0<kernel a b δ σ r := by
  exact add_pos (mul_pos ha (G_pos _ _)) (mul_pos hb (G_pos _ _))
lemma kernel_nearzero {a b δ σ:ℝ} (ha:0<a) (hb:0<b) (hd:0<δ) (hs:0<σ) :
  ∃ M:ℝ, 0<M ∧ ∀ r∈Ioo (0:ℝ) 1, |kernel a b δ σ r|≤M ∧ |deriv (kernel a b δ σ) r|≤M := by
  let M := a+b+a/δ^2+b/σ^2
  have hM:0<M := by unfold M; positivity
  refine ⟨M,hM,fun r hr=>⟨?_,?_⟩⟩
  · rw [abs_of_pos (kernel_pos ha hb δ σ r)]
    unfold kernel M
    have H:=add_le_add (mul_le_of_le_one_right ha.le (G_le δ r)) (mul_le_of_le_one_right hb.le (G_le σ r))
    nlinarith [show 0≤a/δ^2 by positivity,show 0≤b/σ^2 by positivity]
  · have hsum : 0 ≤ a/δ^2*G δ r+b/σ^2*G σ r := add_nonneg (mul_nonneg (by positivity) (G_pos _ _).le) (mul_nonneg (by positivity) (G_pos _ _).le)
    rw [(kernel_deriv hd hs a b r).deriv,abs_mul,abs_neg,abs_of_nonneg hr.1.le,abs_of_nonneg hsum]
    have hp : a/δ^2*G δ r+b/σ^2*G σ r≤a/δ^2+b/σ^2 :=
      add_le_add (mul_le_of_le_one_right (by positivity) (G_le δ r)) (mul_le_of_le_one_right (by positivity) (G_le σ r))
    have hh := mul_le_mul hr.2.le hp hsum zero_le_one
    unfold M; linarith
end
end Sakata
