import Moments
import PeakRatio
import Weighted
import SqrtMoment
namespace PoweredCatalan
open Filter Topology Real
noncomputable section

def atom (j:ℕ) : ℝ := ((j+1:ℕ):ℝ)
def ew (j:ℕ) : ℝ := exp (atom j)/fac (j+1)
def cw (j:ℕ) : ℝ := ew j/√(atom j)
def vw (j:ℕ) : ℝ := wt (j+1)
def sm (n:ℕ) : ℝ := ∑' j:ℕ,ew j*atom j^n
def cm (n:ℕ) : ℝ := ∑' j:ℕ,cw j*atom j^n
def bm (n:ℕ) : ℝ := ∑' j:ℕ,vw j*atom j^n
lemma atom_pos (j:ℕ) : 0<atom j := by unfold atom; positivity
lemma atom_diverge : Tendsto atom atTop atTop := by
  unfold atom
  exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
lemma ew_pos (j:ℕ) : 0<ew j := div_pos (exp_pos _) (fac_pos _)
lemma cw_pos (j:ℕ) : 0<cw j := div_pos (ew_pos _) (sqrt_pos.mpr (atom_pos _))
lemma vw_pos (j:ℕ) : 0<vw j := wt_pos _ (by omega)
lemma sm_sum (n:ℕ) : Summable (fun j:ℕ=>ew j*atom j^n) := by
  have H := (summable_nat_add_iff 1).2 (exp_moment_sum n)
  apply H.congr; intro j
  unfold ew atom
  ring
lemma cm_sum (n:ℕ) : Summable (fun j:ℕ=>cw j*atom j^n) := by
  apply (sm_sum n).of_nonneg_of_le (fun j=>mul_nonneg (cw_pos j).le (pow_nonneg (atom_pos j).le _))
  intro j
  have H : 1≤√(atom j) := by
    apply (Real.le_sqrt (by norm_num) (atom_pos _).le).2
    unfold atom; norm_num
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (atom_pos j).le _)
  unfold cw
  exact div_le_self (ew_pos _).le H
lemma bm_sum (n:ℕ) : Summable (fun j:ℕ=>vw j*atom j^n) :=
  (summable_nat_add_iff 1).2 (moment_summable n)
lemma sm_has (n:ℕ) : HasSum (fun j:ℕ=>ew j*atom j^n) (sm n) := (sm_sum n).hasSum
lemma cm_has (n:ℕ) : HasSum (fun j:ℕ=>ew j*atom j^n/√(atom j)) (cm n) := by
  have E : (fun j:ℕ=>ew j*atom j^n/√(atom j))=(fun j:ℕ=>cw j*atom j^n) := by funext j;unfold cw;ring
  rw [E]
  exact (cm_sum n).hasSum
lemma bm_has (n:ℕ) : HasSum (fun j:ℕ=>vw j*atom j^n) (bm n) := (bm_sum n).hasSum
lemma sm_pos (n:ℕ) : 0<sm n := (mul_pos (ew_pos 0) (pow_pos (atom_pos 0) n)).trans_le
  ((sm_sum n).le_tsum 0 (fun j _=>mul_nonneg (ew_pos j).le (pow_nonneg (atom_pos j).le _)))
lemma cm_pos (n:ℕ) : 0<cm n := (mul_pos (cw_pos 0) (pow_pos (atom_pos 0) n)).trans_le
  ((cm_sum n).le_tsum 0 (fun j _=>mul_nonneg (cw_pos j).le (pow_nonneg (atom_pos j).le _)))
lemma bm_pos (n:ℕ) : 0<bm n := (mul_pos (vw_pos 0) (pow_pos (atom_pos 0) n)).trans_le
  ((bm_sum n).le_tsum 0 (fun j _=>mul_nonneg (vw_pos j).le (pow_nonneg (atom_pos j).le _)))
lemma b_eq_bm {n:ℕ} (hn:0<n) : b n=bm n := by
  rw [b,moment_identity]
  have E := tsum_eq_zero_add' (f:=fun j:ℕ=>wt j*(j:ℝ)^n) (bm_sum n)
  have he : (0:ℝ)^n=0 := zero_pow hn.ne'
  simp only [Nat.cast_zero,he,mul_zero,zero_add] at E
  exact E
/-- Classical Stirling formula, DLMF §5.11(i) Eq.(5.11.3), for the real factorial sequence. -/
def StirlingInput : Prop := Tendsto (fun j:ℕ=>fac j/(√(2*π*(j:ℝ))*((j:ℝ)/exp 1)^j)) atTop (𝓝 1)

/-- Paris (2016), §3.1 Theorem 1 Eq.(3.5), Touchard-polynomial asymptotic
at fixed positive x=e, in the equivalent positive-atom moment normalization. -/
def ParisInput : Prop := Tendsto (fun n:ℕ=>sm n*√(log (TouchPeak.h n))/TouchPeak.peakExp n) atTop (𝓝 1)

lemma log_peak_pos (n:ℕ) : 0<log (TouchPeak.h n) := by
  have H:=log_le_log (exp_pos 1) (TouchPeak.lower n)
  rw [log_exp] at H
  linarith
lemma peak_exp_pos (n:ℕ) : 0<TouchPeak.peakExp n := exp_pos _
lemma shifted_atTop : Tendsto (fun n:ℕ=>n+1) atTop atTop := tendsto_add_atTop_nat 1
lemma predecessor_atTop : Tendsto (fun n:ℕ=>n-1) atTop atTop := tendsto_sub_atTop_nat 1
lemma sm_forward (H:ParisInput) : Tendsto (fun n:ℕ=>sm (n+1)/(TouchPeak.h n*sm n)) atTop (𝓝 1) := by
  have G := ((H.comp shifted_atTop).div H one_ne_zero).mul
    (TouchPeak.adjacent_peak.mul (TouchPeak.adjacent_log.sqrt.inv₀ (by norm_num)))
  norm_num at G
  refine G.congr' (Eventually.of_forall fun n=>?_ )
  change (sm (n+1)*√(log (TouchPeak.h (n+1)))/TouchPeak.peakExp (n+1)) /
    (sm n*√(log (TouchPeak.h n))/TouchPeak.peakExp n) *
    (TouchPeak.peakExp (n+1)/TouchPeak.peakExp n/TouchPeak.h n *
     (√(log (TouchPeak.h (n+1))/log (TouchPeak.h n)))⁻¹) = _
  rw [Real.sqrt_div (log_peak_pos _).le]
  field_simp [(sm_pos n).ne',(log_peak_pos n).ne',(log_peak_pos (n+1)).ne',
    (sqrt_pos.mpr (log_peak_pos n)).ne',(sqrt_pos.mpr (log_peak_pos (n+1))).ne',
    (peak_exp_pos n).ne',(peak_exp_pos (n+1)).ne',(TouchPeak.pos n).ne']
lemma sm_backward (H:ParisInput) : Tendsto (fun n:ℕ=>TouchPeak.h n*sm (n-1)/sm n) atTop (𝓝 1) := by
  have L := ((TouchPeak.adjacent_h.div (sm_forward H) one_ne_zero).comp predecessor_atTop)
  rw [div_one] at L
  refine L.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  change (TouchPeak.h (n-1+1)/TouchPeak.h (n-1))/(sm (n-1+1)/(TouchPeak.h (n-1)*sm (n-1)))=_
  rw [Nat.sub_add_cancel hn]
  field_simp [(TouchPeak.pos (n-1)).ne',(sm_pos (n-1)).ne',(sm_pos n).ne']
lemma sqrt_moment_limit (H:ParisInput) : Tendsto (fun n=>√(TouchPeak.h n)*cm n/sm n) atTop (𝓝 1) :=
  TouchPeak.sqrt_moment (fun j=>(ew_pos j).le) atom_pos sm_has cm_has sm_pos TouchPeak.pos (sm_forward H) (sm_backward H)
lemma weight_limit (H:StirlingInput) : Tendsto (fun j=>vw j/cw j) atTop (𝓝 (exp (-1)/√(2*π))) := by
  have G := (L_limit.comp shifted_atTop).div ((H.comp shifted_atTop).mul_const (√(2*π)))
    (by rw [one_mul]; exact (sqrt_pos.mpr (by positivity : 0<2*π)).ne')
  rw [one_mul] at G
  refine G.congr' (Eventually.of_forall fun j=>?_)
  change L (j+1)/( (fac (j+1)/(√(2*π*atom j)*(atom j/exp 1)^(j+1)))*√(2*π)) = vw j/cw j
  rw [Real.sqrt_mul (by positivity : 0≤2*π)]
  unfold vw wt base cw ew atom
  rw [div_pow,←Real.exp_nat_mul]
  simp only [mul_one]
  field_simp [(fac_pos (j+1)).ne', (exp_pos (((j+1:ℕ):ℝ))).ne',
      (sqrt_pos.mpr (show 0<(((j+1:ℕ):ℝ)) by positivity)).ne',(sqrt_pos.mpr (show 0<2*π by positivity)).ne',
      (show (((j+1:ℕ):ℝ))^(j+1)≠0 by positivity)]
lemma b_normalized (H:ParisInput) (J:StirlingInput) :
    Tendsto (fun n=>b n*√(TouchPeak.h n)/sm n) atTop (𝓝 (exp (-1)/√(2*π))) := by
  have G : Tendsto (fun n=>bm n/cm n) atTop (𝓝 (exp (-1)/√(2*π))) := CatalanConv.weighted_transfer (fun j=>(atom_pos j).le)
    (Eventually.of_forall cw_pos) (fun n=>(cm_sum n).hasSum) bm_has (Eventually.of_forall cm_pos)
    (fun j=>CatalanConv.moment_small cw_pos (fun j=>(atom_pos j).le) atom_diverge (fun n=>(cm_sum n).hasSum) j)
    (weight_limit J)
  have Z:=G.mul (sqrt_moment_limit H)
  rw [mul_one] at Z
  refine Z.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change bm n/cm n*(√(TouchPeak.h n)*cm n/sm n)=_
  rw [b_eq_bm hn]
  field_simp [(cm_pos n).ne',(sm_pos n).ne']
end
end PoweredCatalan
