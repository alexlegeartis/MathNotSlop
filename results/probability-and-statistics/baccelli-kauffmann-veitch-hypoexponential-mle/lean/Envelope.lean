import Continuity
open Set Filter Topology MeasureTheory
namespace BKV
noncomputable section
lemma exp_lower {c x : ℝ} (hc : 0<c) (hx : 0<x) :
    c/(1+c)*min x 1≤1-Real.exp (-c*x) := by
  let y := min x 1
  have hy : 0<y := lt_min hx zero_lt_one
  have hy1 : y≤1 := min_le_right _ _
  have hyx : y≤x := min_le_left _ _
  have hcy : 0<c*y := mul_pos hc hy
  have hab : 0<1+c*y := by positivity
  have hh : (Real.exp (c*y))⁻¹≤(1+c*y)⁻¹ :=
    (inv_le_inv₀ (Real.exp_pos _) hab).2 (by simpa [add_comm] using Real.add_one_le_exp (c*y))
  have HE : 1-Real.exp (-c*y) ≤ 1-Real.exp (-c*x) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hyx hc.le])) _
  have HE' : 1-(Real.exp (c*y))⁻¹≤1-Real.exp (-c*x) := by
    rw [←Real.exp_neg,show -(c*y)= -c*y by ring]
    exact HE
  have H1 : c*y/(1+c*y) ≤ 1-(Real.exp (c*y))⁻¹ := by
    have H2 : c*y/(1+c*y)=1-(1+c*y)⁻¹ := by field_simp [hab.ne'] <;> ring
    rw [H2]
    exact sub_le_sub_left hh _
  calc
    _ = c*y/(1+c) := by unfold y; ring
    _ ≤ c*y/(1+c*y) := by
      exact div_le_div_of_nonneg_left hcy.le hab (by nlinarith only [mul_le_mul_of_nonneg_left hy1 hc.le])
    _ ≤ _ := H1.trans HE'
def alpha (k : ℕ) (l : ℝ) : ℝ := (l/((k:ℝ)+1))/(1+l/((k:ℝ)+1))
def envelope (k : ℕ) (l u x : ℝ) : ℝ :=
  |Real.log l|+|Real.log u|+(k:ℝ)*|Real.log (alpha k l)|+
  ((k:ℝ)+1)*u*|x|+(k:ℝ)*|Real.log (min x 1)|
variable {k : ℕ} (μ : Measure (Sample k)) [IsProbabilityMeasure μ]
lemma log_density_upper (hμ : UnitExpLaw μ) {p : Param k} (hp : Good p) {x : ℝ} (hx : 0<x) :
    logDensity μ p x≤Real.log p.1-p.1*x+(k:ℝ)*Real.log (1+p.1*x) := by
  have H := Real.log_le_log (density_pos μ hμ hp hx) (density_upper μ hμ hp hx)
  have he : 0<1+p.1*x := add_pos zero_lt_one (mul_pos hp.1 hx)
  have ha := hp.1.ne'
  rw [Real.log_mul (mul_ne_zero ha (Real.exp_pos _).ne') (pow_ne_zero _ he.ne'),
    Real.log_mul ha (Real.exp_pos _).ne',Real.log_exp,Real.log_pow] at H
  unfold logDensity
  linarith
lemma log_envelope (hμ : UnitExpLaw μ) {p : Param k} {l u x : ℝ} (hl : 0<l)
    (hp : p∈box k l u) (hx : 0<x) : |logDensity μ p x|≤envelope k l u x := by
  have hg := box_good hl hp
  have hu : 0<u := hg.1.trans_le hp.1.2
  have hα : 0<alpha k l := by unfold alpha; positivity
  have hmin : 0<min x 1 := lt_min hx zero_lt_one
  have he : alpha k l*min x 1≤1-Real.exp (-threshold k l x) := by
    convert exp_lower (c:=l/((k:ℝ)+1)) (by positivity) hx using 1 <;> simp only [alpha,threshold] <;> ring
  have Hlow := density_lower μ hμ hg hl hp.1.1 hp.1.2 hx
  have Hpow := pow_le_pow_left₀ (mul_nonneg hα.le hmin.le) he k
  have H := (mul_le_mul_of_nonneg_left Hpow (show 0≤l*Real.exp (-u*x) by positivity)).trans Hlow
  have Hl := Real.log_le_log (show 0<l*Real.exp (-u*x)*(alpha k l*min x 1)^k by positivity) H
  rw [Real.log_mul (mul_ne_zero hl.ne' (Real.exp_pos _).ne') (pow_ne_zero _ (mul_ne_zero hα.ne' hmin.ne')),
    Real.log_mul hl.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_pow,Real.log_mul hα.ne' hmin.ne'] at Hl
  have Hu := log_density_upper μ hμ hg hx
  have Hlog := Real.log_le_sub_one_of_pos (show 0<1+p.1*x from add_pos zero_lt_one (mul_pos hg.1 hx))
  have H' := Real.log_le_log hg.1 hp.1.2
  unfold logDensity at Hu
  unfold envelope
  rw [abs_le]
  constructor
  · rw [abs_of_pos hx]
    have h1 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr (neg_abs_le (Real.log (alpha k l))))
    have h2 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr (neg_abs_le (Real.log (min x 1))))
    have h3 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (mul_nonneg hu.le hx.le)
    unfold logDensity
    linarith only [Hl,h1,h2,h3,neg_abs_le (Real.log l),abs_nonneg (Real.log u)]
  · rw [abs_of_pos hx]
    have h1 := mul_le_mul_of_nonneg_left (show Real.log (1+p.1*x)≤p.1*x by linarith only [Hlog]) (Nat.cast_nonneg (α:=ℝ) k)
    have h2 := mul_nonneg hg.1.le hx.le
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp.1.2 hx.le) (Nat.cast_nonneg (α:=ℝ) k)
    have h4 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (abs_nonneg (Real.log (alpha k l)))
    have h5 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (abs_nonneg (Real.log (min x 1)))
    unfold logDensity
    linarith only [Hu,H',h1,h2,h3,h4,h5,le_abs_self (Real.log u),abs_nonneg (Real.log l),mul_nonneg hu.le hx.le]
lemma envelope_integrable (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (k : ℕ) (l u : ℝ) (hm : Integrable id ν) (hlog : Integrable (fun x => Real.log (min x 1)) ν) :
    Integrable (envelope k l u) ν := by
  unfold envelope
  apply Integrable.add
  · exact (integrable_const _).add (hm.abs.const_mul _)
  · exact hlog.abs.const_mul _
end
end BKV
