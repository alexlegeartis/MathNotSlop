import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open Set Filter
open scoped BigOperators Topology
namespace ExpStar
noncomputable section

abbrev PositiveRates {ι:Type*} (lam:ι→ℝ) : Prop := ∀ i,0<lam i

def oneCDF (a t:ℝ) : ℝ := 1-Real.exp (-a*t)
def cdf {ι:Type*} [Fintype ι] (lam:ι→ℝ) (t:ℝ) : ℝ := ∏ i,oneCDF (lam i) t
lemma one_pos {a t:ℝ} (ha:0<a) (ht:0<t) : 0<oneCDF a t := by
  unfold oneCDF
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
lemma one_lt_one (a t:ℝ) : oneCDF a t<1:=by unfold oneCDF; linarith [Real.exp_pos (-a*t)]
lemma one_mono {a s t:ℝ} (ha:0<a) (hst:s<t) : oneCDF a s<oneCDF a t := by
  unfold oneCDF
  have H:=Real.exp_lt_exp.mpr (show -a*t < -a*s by nlinarith)
  linarith
lemma one_rate_mono {a b t:ℝ} (ht:0<t) (hab:a≤b) : oneCDF a t≤oneCDF b t := by
  unfold oneCDF
  have H:=Real.exp_le_exp.mpr (show -b*t ≤ -a*t by nlinarith)
  linarith
lemma cdf_pos {ι:Type*} [Fintype ι] {lam:ι→ℝ} (h:PositiveRates lam) {t:ℝ} (ht:0<t) : 0<cdf lam t :=
  Finset.prod_pos (fun i _=>one_pos (h i) ht)
lemma cdf_lt_one {ι:Type*} [Fintype ι] [Nonempty ι] {lam:ι→ℝ} (h:PositiveRates lam) {t:ℝ} (ht:0<t) : cdf lam t<1 := by
  classical
  unfold cdf
  simpa using (Finset.prod_lt_prod_of_nonempty (s:=Finset.univ) (f:=fun i=>oneCDF (lam i) t) (g:=fun _=>1)
    (fun i _=>one_pos (h i) ht) (fun i _=>one_lt_one _ _) Finset.univ_nonempty)
lemma cdf_strictMono {ι:Type*} [Fintype ι] [Nonempty ι] {lam:ι→ℝ} (h:PositiveRates lam) : StrictMonoOn (cdf lam) (Ioi 0) := by
  intro s hs t ht hst
  unfold cdf
  exact Finset.prod_lt_prod_of_nonempty (fun i _=>one_pos (h i) hs) (fun i _=>one_mono (h i) hst) Finset.univ_nonempty
lemma cdf_le_iff {ι:Type*} [Fintype ι] [Nonempty ι] {lam:ι→ℝ} (h:PositiveRates lam) {s t:ℝ} (hs:0<s) (ht:0<t) :
    cdf lam s≤cdf lam t ↔ s≤t := by
  constructor
  · intro H
    by_contra hn
    exact (not_le_of_gt (cdf_strictMono h ht hs (lt_of_not_ge hn))) H
  · exact (cdf_strictMono h).monotoneOn hs ht
lemma cdf_lt_iff {ι:Type*} [Fintype ι] [Nonempty ι] {lam:ι→ℝ} (h:PositiveRates lam) {s t:ℝ} (hs:0<s) (ht:0<t) :
    cdf lam s<cdf lam t ↔ s<t := by
  rw [lt_iff_not_ge,lt_iff_not_ge,cdf_le_iff h ht hs]
lemma cdf_zero {ι:Type*} [Fintype ι] [Nonempty ι] (lam:ι→ℝ) : cdf lam 0=0 := by
  unfold cdf oneCDF
  simp [Fintype.card_ne_zero]
lemma cdf_cont {ι:Type*} [Fintype ι] (lam:ι→ℝ) : Continuous (cdf lam) := by
  unfold cdf oneCDF
  exact continuous_finsetProd _ (fun i _=>continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
lemma cdf_atTop {ι:Type*} [Fintype ι] {lam:ι→ℝ} (h:PositiveRates lam) : Tendsto (cdf lam) atTop (𝓝 1) := by
  unfold cdf oneCDF
  have H: ∀ i:ι,Tendsto (fun t:ℝ=>1-Real.exp (-lam i*t)) atTop (𝓝 1) := by
    intro i
    have L: Tendsto (fun t:ℝ=> -lam i*t) atTop atBot := (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos (h i))).mpr tendsto_id
    simpa only [sub_zero,Function.comp_def] using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp L)
  simpa using tendsto_finsetProd (s:=Finset.univ) (fun i _=>H i)

lemma cdf_surject {ι:Type*} [Fintype ι] [Nonempty ι] {lam:ι→ℝ} (h:PositiveRates lam) {u:ℝ} (hu:0<u) (hu':u<1) :
    ∃ t:ℝ,0<t ∧ cdf lam t=u := by
  obtain ⟨b,hb,hb'⟩:=((eventually_gt_atTop (0:ℝ)).and ((cdf_atTop h).eventually (lt_mem_nhds hu'))).exists
  have H:u∈Icc (cdf lam 0) (cdf lam b):=⟨by rw [cdf_zero]; exact hu.le,hb'.le⟩
  obtain ⟨x,hx,hx'⟩:=intermediate_value_Icc hb.le (cdf_cont lam).continuousOn H
  have hxp:0<x:=by
    by_contra hn
    have he:x=0:=le_antisymm (le_of_not_gt hn) hx.1
    rw [he,cdf_zero] at hx'
    linarith
  exact ⟨x,hxp,hx'⟩

/-- The unique positive inverse of the actual maximum CDF, for 0<u<1. -/
def quantile {ι:Type*} [Fintype ι] (lam:ι→ℝ) (u:ℝ) : ℝ := by
  classical
  exact if h:∃ t:ℝ,0<t ∧ cdf lam t=u then Classical.choose h else 0
lemma quantile_spec {ι:Type*} [Fintype ι] [Nonempty ι] {lam:ι→ℝ} (h:PositiveRates lam) {u:ℝ} (hu:0<u) (hu':u<1) :
    0<quantile lam u ∧ cdf lam (quantile lam u)=u := by
  classical
  unfold quantile
  rw [dif_pos (cdf_surject h hu hu')]
  exact Classical.choose_spec (cdf_surject h hu hu')
lemma quantile_cdf {ι:Type*} [Fintype ι] [Nonempty ι] {lam:ι→ℝ} (h:PositiveRates lam) {t:ℝ} (ht:0<t) : quantile lam (cdf lam t)=t := by
  obtain ⟨hp,he⟩:=quantile_spec h (cdf_pos h ht) (cdf_lt_one h ht)
  exact (cdf_strictMono h).injOn hp ht he

def ratio {ι κ:Type*} [Fintype ι] [Fintype κ] (lam:ι→ℝ) (theta:κ→ℝ) (t:ℝ) : ℝ := quantile theta (cdf lam t)/t
/-- Literal star-transform order from the original question. -/
def Star {ι κ:Type*} [Fintype ι] [Fintype κ] (lam:ι→ℝ) (theta:κ→ℝ) : Prop := MonotoneOn (ratio lam theta) (Ioi 0)

lemma ratio_pos {ι κ:Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] {lam:ι→ℝ} {theta:κ→ℝ}
    (hl:PositiveRates lam) (htheta:PositiveRates theta) {t:ℝ} (ht:0<t) : 0<ratio lam theta t :=
  div_pos (quantile_spec htheta (cdf_pos hl ht) (cdf_lt_one hl ht)).1 ht
lemma scale_le_ratio {ι κ:Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] {lam:ι→ℝ} {theta:κ→ℝ}
    (hl:PositiveRates lam) (htheta:PositiveRates theta) {c t:ℝ} (hc:0<c) (ht:0<t) :
    cdf theta (c*t)≤cdf lam t ↔ c≤ratio lam theta t := by
  obtain ⟨hpos,he⟩:=quantile_spec htheta (cdf_pos hl ht) (cdf_lt_one hl ht)
  rw [←he,cdf_le_iff htheta (mul_pos hc ht) hpos]
  exact (le_div_iff₀ ht).symm
lemma scale_lt_ratio {ι κ:Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] {lam:ι→ℝ} {theta:κ→ℝ}
    (hl:PositiveRates lam) (htheta:PositiveRates theta) {c t:ℝ} (hc:0<c) (ht:0<t) :
    cdf theta (c*t)<cdf lam t ↔ c<ratio lam theta t := by
  obtain ⟨hpos,he⟩:=quantile_spec htheta (cdf_pos hl ht) (cdf_lt_one hl ht)
  rw [←he,cdf_lt_iff htheta (mul_pos hc ht) hpos]
  exact (lt_div_iff₀ ht).symm

/-- Single-crossing characterization, including equality at the first time. -/
theorem star_iff_scales {ι κ:Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] {lam:ι→ℝ} {theta:κ→ℝ}
    (hl:PositiveRates lam) (htheta:PositiveRates theta) : Star lam theta ↔
    ∀ c s t:ℝ,0<c → 0<s → s≤t → cdf theta (c*s)≤cdf lam s → cdf theta (c*t)≤cdf lam t := by
  constructor
  · intro H c s t hc hs hst Hs
    have ht:=hs.trans_le hst
    exact (scale_le_ratio hl htheta hc ht).mpr (((scale_le_ratio hl htheta hc hs).mp Hs).trans (H hs ht hst))
  · intro H s hs t ht hst
    have hc:=ratio_pos hl htheta hs
    exact (scale_le_ratio hl htheta hc ht).mp (H _ _ _ hc hs hst ((scale_le_ratio hl htheta hc hs).mpr le_rfl))

theorem nonstar_cross {ι κ:Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] {lam:ι→ℝ} {theta:κ→ℝ}
    (hl:PositiveRates lam) (htheta:PositiveRates theta) {c s t:ℝ} (hc:0<c) (hs:0<s) (hst:s≤t)
    (h1:cdf theta (c*s)≤cdf lam s) (h2:cdf lam t<cdf theta (c*t)) : ¬Star lam theta := by
  intro h; exact (not_le_of_gt h2) ((star_iff_scales hl htheta).mp h c s t hc hs hst h1)

theorem nonstar_reverse_cross {ι κ:Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] {lam:ι→ℝ} {theta:κ→ℝ}
    (hl:PositiveRates lam) (htheta:PositiveRates theta) {c s t:ℝ} (hc:0<c) (hs:0<s) (hst:s≤t)
    (h1:cdf lam s≤cdf theta (c*s)) (h2:cdf theta (c*t)<cdf lam t) : ¬Star theta lam := by
  apply nonstar_cross htheta hl (c:=1/c) (s:=c*s) (t:=c*t) (one_div_pos.mpr hc) (mul_pos hc hs) (mul_le_mul_of_nonneg_left hst hc.le)
  · simpa only [show 1/c*(c*s)=s by field_simp [hc.ne']] using h1
  · simpa only [show 1/c*(c*t)=t by field_simp [hc.ne']] using h2

/-- Sorted increasingly, equal sums, proper lower-prefix inequalities. -/
def Majorized {n:ℕ} (lam theta:Fin n→ℝ) : Prop := Monotone lam ∧ Monotone theta ∧
  (∑ i,lam i)=(∑ i,theta i) ∧ ∀ k:ℕ, k≤n → (∑ i∈Finset.univ.filter (fun i:Fin n=>i.val<k),theta i)≤∑ i∈Finset.univ.filter (fun i:Fin n=>i.val<k),lam i

def StrictMajorized {n:ℕ} (lam theta:Fin n→ℝ) : Prop := StrictMono lam ∧ StrictMono theta ∧
  (∑ i,lam i)=(∑ i,theta i) ∧ ∀ k:ℕ,0<k → k<n → (∑ i∈Finset.univ.filter (fun i:Fin n=>i.val<k),theta i)<∑ i∈Finset.univ.filter (fun i:Fin n=>i.val<k),lam i

end
end ExpStar
