import Touchard
import SmallQ
import MomentConvex
import QuotientBound
namespace PoweredCatalan
open Filter Topology Real
noncomputable section
abbrev peak := TouchPeak.h
def cn : ℝ := exp (-1)/√(2*π)
lemma cn_pos : 0<cn := div_pos (exp_pos _) (sqrt_pos.mpr (by positivity))

lemma b_forward (H:ParisInput) (J:StirlingInput) :
    Tendsto (fun n=>b (n+1)/(peak n*b n)) atTop (𝓝 1) := by
  have B := b_normalized H J
  have G := ((B.comp shifted_atTop).div B cn_pos.ne').mul
    ((sm_forward H).mul ((TouchPeak.adjacent_h.sqrt).inv₀ (by norm_num)))
  change Tendsto _ atTop (𝓝 (cn/cn*(1*(√(1:ℝ))⁻¹))) at G
  rw [div_self cn_pos.ne'] at G
  norm_num at G
  refine G.congr' (Eventually.of_forall fun n=>?_ )
  change (b (n+1)*√(peak (n+1))/sm (n+1))/(b n*√(peak n)/sm n) *
    (sm (n+1)/(peak n*sm n) * (√(peak (n+1)/peak n))⁻¹)=_
  rw [Real.sqrt_div (TouchPeak.pos _).le]
  field_simp [(sm_pos n).ne',(sm_pos (n+1)).ne',(b_pos n).ne',
    (TouchPeak.pos n).ne',(sqrt_pos.mpr (TouchPeak.pos n)).ne',
    (sqrt_pos.mpr (TouchPeak.pos (n+1))).ne']
lemma b_backward (H:ParisInput) (J:StirlingInput) :
    Tendsto (fun n=>peak n*b (n-1)/b n) atTop (𝓝 1) := by
  have L := ((TouchPeak.adjacent_h.div (b_forward H J) one_ne_zero).comp predecessor_atTop)
  rw [div_one] at L
  refine L.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  change (peak (n-1+1)/peak (n-1))/(b (n-1+1)/(peak (n-1)*b (n-1)))=_
  rw [Nat.sub_add_cancel hn]
  field_simp [(TouchPeak.pos (n-1)).ne',(b_pos (n-1)).ne',(b_pos n).ne']
lemma b_back_small (H:ParisInput) (J:StirlingInput) :
    Tendsto (fun n=>b (n-1)/b n) atTop (𝓝 0) := by
  have G := (b_backward H J).mul (tendsto_inv_atTop_zero.comp TouchPeak.diverge)
  rw [mul_zero] at G
  exact G.congr' (Eventually.of_forall fun n=>by
    change peak n*b (n-1)/b n*(peak n)⁻¹=_
    field_simp [(TouchPeak.pos n).ne',(b_pos n).ne'])
lemma peak_square : Tendsto (fun n:ℕ=>(n:ℝ)/(peak n*peak (n-1))) atTop (𝓝 0) := by
  have LL : Tendsto (fun x:ℝ=>log x/x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have G := ((LL.comp TouchPeak.diverge).sub
    (tendsto_inv_atTop_zero.comp TouchPeak.diverge)).mul (TouchPeak.adjacent_h.comp predecessor_atTop)
  norm_num at G
  refine G.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  change (log (peak n)/peak n-(peak n)⁻¹)*(peak (n-1+1)/peak (n-1))=_
  rw [Nat.sub_add_cancel hn,←TouchPeak.eqn n]
  field_simp [(TouchPeak.pos n).ne',(TouchPeak.pos (n-1)).ne']
lemma b_back_two_small (H:ParisInput) (J:StirlingInput) :
    Tendsto (fun n:ℕ=>(n:ℝ)*b (n-2)/b n) atTop (𝓝 0) := by
  have G := ((b_backward H J).mul ((b_backward H J).comp predecessor_atTop)).mul peak_square
  norm_num at G
  refine G.congr' (Eventually.of_forall fun n=>?_ )
  change (peak n*b (n-1)/b n*(peak (n-1)*b (n-1-1)/b (n-1)))*((n:ℝ)/(peak n*peak (n-1)))=_
  rw [show n-1-1=n-2 by omega]
  field_simp [(TouchPeak.pos n).ne',(TouchPeak.pos (n-1)).ne',(b_pos n).ne',(b_pos (n-1)).ne']
lemma b_growth (R:ℕ) : Tendsto (fun n=>(R:ℝ)^n/b n) atTop (𝓝 0) := by
  have G:=CatalanConv.moment_small vw_pos (fun j=>(atom_pos j).le) atom_diverge bm_has R
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds G ?_ ?_
  · exact Eventually.of_forall fun n=>div_nonneg (by positivity) (b_pos n).le
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [b_eq_bm hn]
  apply div_le_div_of_nonneg_right _ (bm_pos n).le
  apply pow_le_pow_left₀ (by positivity)
  unfold atom
  exact_mod_cast Nat.le_succ R
lemma denom_small (H:ParisInput) (J:StirlingInput) : Tendsto (fun n=>denom n/b n) atTop (𝓝 0) := by
  have G:= (Q_small b_pos b_growth).sub (b_back_small H J)
  rw [sub_zero] at G
  refine G.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold b denom
  rw [Nat.succ_sub_one,sub_div]
lemma b_logconvex : Monotone (fun i=>b (i+1)/b i) :=
  CatalanConv.moment_ratio wt_nonneg (fun j : ℕ=>show 0≤(j:ℝ) by positivity) b_pos moment_hasSum
theorem f_asymp (H:ParisInput) (J:StirlingInput) : Tendsto (fun n=>f n/b n) atTop (𝓝 (1/exp 1)) :=
  (CatalanConv.quotient_limit b_pos (exp_pos 1) denom_recurrence
    (CatalanConv.mass_small b_pos b_logconvex (b_back_small H J) (b_back_two_small H J) (denom_small H J))).2

/-- Positive normalizer in the explicit Lambert-W-free form of the full
equivalent, with u(n)(log u(n)-1)=n. -/
def normalizer (n:ℕ) : ℝ := exp (peak n-2)*(peak n/exp 1)^n /
  (√(2*π)*peak n*√(peak n)*√(log (peak n)))
lemma normalizer_eq (n:ℕ) :
    normalizer n=(exp (-2)/√(2*π))*TouchPeak.peakExp n /
      (peak n*√(peak n)*√(log (peak n))) := by
  have hp:=TouchPeak.pos n
  have He : (peak n/exp 1)^n = exp ((n:ℝ)*(log (peak n)-1)) := by
    rw [Real.exp_nat_mul,Real.exp_sub,Real.exp_log hp]
  rw [normalizer,He,←exp_add]
  have E : peak n-2+(n:ℝ)*(log (peak n)-1)= -2+TouchPeak.phi n (peak n) := by
    unfold TouchPeak.phi
    linarith [TouchPeak.eqn n]
  rw [E,exp_add,TouchPeak.peakExp]
  ring

theorem powered_asymptotic (H:ParisInput) (J:StirlingInput) (K:CallanInput) :
    Tendsto (fun n:ℕ=>(avoidCount n:ℝ)/normalizer n) atTop (𝓝 1) := by
  have A := (f_asymp H J).comp predecessor_atTop
  have B := b_backward H J
  have C := b_normalized H J
  have D := H
  have L := (((A.mul B).mul C).mul D).div_const (exp (-2)/√(2*π))
  have E : (1/exp 1*1*(exp (-1)/√(2*π))*1)/(exp (-2)/√(2*π))=1 := by
    rw [show (-2:ℝ)=(-1)+(-1) by norm_num,Real.exp_add]
    simp only [Real.exp_neg]
    field_simp [exp_ne_zero, (sqrt_pos.mpr (show 0<2*π by positivity)).ne']
    <;> ring
  change Tendsto _ atTop (𝓝 ((1/exp 1*1*(exp (-1)/√(2*π))*1)/(exp (-2)/√(2*π)))) at L
  rw [E] at L
  refine L.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  -- Callan's exact count and f_{n-1}=p_n
  rw [K n,normalizer_eq]
  have hf : f (n-1)=(p n:ℝ) := by rw [f_count,Nat.sub_add_cancel hn]
  change ((f (n-1)/b (n-1)*(peak n*b (n-1)/b n))*(b n*√(peak n)/sm n)*
         (sm n*√(log (peak n))/TouchPeak.peakExp n))/(exp (-2)/√(2*π))=_
  rw [hf]
  field_simp [(b_pos n).ne',(b_pos (n-1)).ne',(sm_pos n).ne',(peak_exp_pos n).ne',
    (sqrt_pos.mpr (TouchPeak.pos n)).ne',(sqrt_pos.mpr (log_peak_pos n)).ne',
    (sqrt_pos.mpr (show 0<2*π by positivity)).ne',exp_ne_zero]
end
end PoweredCatalan
