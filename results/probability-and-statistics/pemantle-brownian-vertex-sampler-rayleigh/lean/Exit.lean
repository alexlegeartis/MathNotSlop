import Ball
import Law
import Mathlib.MeasureTheory.Integral.IntegrableOn
namespace BrownVertex
open Set MeasureTheory Real Filter
open scoped ENNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω] {M : BrownianFamily Ω}
variable (H : ExitFacts M) (L : Law)
def StrictHyp (p : Pt) : Prop := ∀ i, 0 < chart p i ∧ chart p i < 1
/-- Strong Markov restarting of the face-glued vertex law on any relatively compact open
subdomain of the full-dimensional interior in the isometric chart. The final identification
with the actual finite-face sampler is in the model bridge. -/
def Restart : Prop := ∀ p S, IsOpen S → IsCompact (closure S) → p ∈ S →
  (∀ z ∈ S, StrictHyp z) → (∀ z ∈ closure S, hyp (chart z)) → ∀ i,
  (∫ z, L.w z i ∂exitLaw M p S) = L.w p i
lemma strict_hyp {p : Pt} (h : interiorCone p) (hr : rr p < 1) : StrictHyp p := by
  have x := abs_lt.mp h.1
  have y := abs_lt.mp h.2
  intro i
  fin_cases i <;> simp [chart,U,V,A,B] <;> constructor <;> linarith
lemma D_restart (R : Restart (M:=M) L) {p : Pt} {d : ℝ} (hd : 0 ≤ d)
    {q : Bool} (hp : p ∈ D d q) (i : Fin 6) :
    (∫ z, L.w z i ∂exitLaw M p (D d q)) = L.w p i := by
  apply R p _ (D_open d q) (D_cmp hd q) hp
  · intro z hz
    exact strict_hyp hz.2.2.1 (hz.2.1.trans (by norm_num))
  · intro z hz
    have hc := closure_sub d q hz
    exact cone_hyp hc.2.2.1 (hc.2.1.trans (by norm_num))
lemma cap_h {p : Pt} (hr : rr p = 1/2) (hc : cone p) : 1/20 ≤ h p := by
  have H := (h_bounds (by rw [hr]; norm_num) hc).1
  rw [hr] at H
  have E : ((1/2:ℝ)^((9:ℝ)/4))^4 = (1/2:ℝ)^9 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]
    norm_num
  have J : (1/5:ℝ) ≤ (1/2:ℝ)^((9:ℝ)/4) := by
    by_contra! h
    have K := pow_lt_pow_left₀ h (by positivity : 0 ≤ (1/2:ℝ)^((9:ℝ)/4)) (by decide : 4 ≠ 0)
    rw [E] at K
    norm_num at K
  linarith
include H in
lemma int_h_bound {p : Pt} {d : ℝ} (hd : 0 < d) {q : Bool} (hp : p ∈ D d q) :
    Integrable h (exitLaw M p (D d q)) ∧ (∫ z, h z ∂exitLaw M p (D d q)) ≤ h p := by
  have E := H.dynkin p (D d q) {z | 0 < rr z} h (D_open d q) (D_cmp hd.le q) hp
    (isOpen_lt continuous_const ctR) (D_pos hd q) h_smooth
  have HH := (H.occ_inside p (D d q) (D_open d q) (D_cmp hd.le q) hp).mono
    (fun z hz => lap_h_nonpos (hd.trans hz.1) ⟨hz.2.2.1.1.le,hz.2.2.1.2.le⟩)
  have J := integral_nonpos_of_ae HH
  exact ⟨E.1,by linarith [E.2.2]⟩
include H in
lemma exit_bound {p : Pt} {d : ℝ} (hd : 0 < d) {q : Bool} (hp : p ∈ D d q) :
    ∀ᵐ z ∂exitLaw M p (D d q), z ∈ C d q ∧ (rr z = d ∨ rr z = 1/2 ∨ facet z ∨ q=true ∧ (xx z=0 ∨ yy z=0)) :=
  (H.exit_frontier p _ (D_open d q) (D_cmp hd.le q) hp).mono fun _ hz => frontier_cases hz
include H in
lemma exit_q_int {p : Pt} {d : ℝ} (hd : 0 < d) {q : Bool} (hp : p ∈ D d q) :
    Integrable (Q L) (exitLaw M p (D d q)) := by
  letI := H.exit_prob p (D d q) (D_open d q) (D_cmp hd.le q) hp
  apply Integrable.of_bound (L.meas 5).aestronglyMeasurable (1/2)
  filter_upwards [exit_bound H hd hp] with z hz
  obtain ⟨q0,qr,_⟩ := L.cap_bounds (hd.trans_le hz.1.1) hz.1.2.2.1 (hz.1.2.1.trans (by norm_num))
  rw [Real.norm_eq_abs]
  change |Q L z| ≤ 1/2
  rw [abs_of_nonneg q0]
  exact qr.trans hz.1.2.1
include H in
lemma exit_f_int {p : Pt} {d : ℝ} (hd : 0 < d) {q : Bool} (hp : p ∈ D d q) :
    Integrable (F L) (exitLaw M p (D d q)) := by
  letI := H.exit_prob p _ (D_open d q) (D_cmp hd.le q) hp
  apply Integrable.of_bound (L.meas 3).aestronglyMeasurable (1/2)
  filter_upwards [exit_bound H hd hp] with z hz
  obtain ⟨_,_,f0,fr,_,_⟩ := L.cap_bounds (hd.trans_le hz.1.1) hz.1.2.2.1 (hz.1.2.1.trans (by norm_num))
  rw [Real.norm_eq_abs]
  change |F L z| ≤ 1/2
  rw [abs_of_nonneg f0]
  exact fr.trans hz.1.2.1
lemma q_at_exit {d : ℝ} (hd : 0 < d) {z : Pt}
    (hz : z ∈ C d false ∧ (rr z = d ∨ rr z=1/2 ∨ facet z ∨ false=true ∧ (xx z=0 ∨ yy z=0))) :
    Q L z ≤ d+20*h z := by
  have r := hd.trans_le hz.1.1
  have hc := hz.1.2.2.1
  have ht := hz.1.2.1.trans (show (1/2:ℝ) ≤ 1 by norm_num)
  obtain ⟨q0,qr,_⟩ := L.cap_bounds r hc ht
  have h0 := (h_bounds r hc).1
  have hpos : 0 ≤ h z := (by positivity : 0 ≤ rr z^((9:ℝ)/4)/4).trans h0
  rcases hz.2 with he|he|he|he
  · linarith
  · have K := cap_h he hc; linarith
  · rw [L.q_facet hc ht he]; positivity
  · cases he.1
include H in
lemma rare_trunc (R : Restart (M:=M) L) {d e : ℝ} (hd : 0 < d) (he : d < e) (ht : e < 1/2) :
    Q L (start e) ≤ d+20*e^((9:ℝ)/4) := by
  have hp := start_mem he (hd.trans he) ht false
  letI := H.exit_prob (start e) _ (D_open d false) (D_cmp hd.le false) hp
  have hb := int_h_bound H hd hp
  have hi := (integrable_const d).add (hb.1.const_mul 20)
  have E := integral_mono_ae (exit_q_int H L hd hp) hi ((exit_bound H hd hp).mono (fun z hz => q_at_exit L hd hz))
  simp only [Pi.add_apply] at E
  rw [show (∫ z, Q L z ∂exitLaw M (start e) (D d false)) = Q L (start e) from D_restart L R hd.le hp 5,
    integral_add (integrable_const d) (hb.1.const_mul 20),integral_const,probReal_univ,one_smul,integral_const_mul] at E
  have H' := (h_bounds (p:=start e) (hd.trans he) ⟨hp.2.2.1.1.le,hp.2.2.1.2.le⟩).2
  exact E.trans (by change d+20*(∫ z, h z ∂exitLaw M (start e) (D d false)) ≤ d+20*(rr (start e))^((9:ℝ)/4); linarith [hb.2,H'])
include H in
lemma rare (R : Restart (M:=M) L) {e : ℝ} (he : 0 < e) (ht : e < 1/2) :
    Q L (start e) ≤ 20*e^((9:ℝ)/4) := by
  by_contra! h
  let d := min (e/2) ((Q L (start e)-20*e^((9:ℝ)/4))/2)
  have hd : 0 < d := lt_min (by positivity) (by linarith)
  have de : d < e := (min_le_left _ _).trans_lt (by linarith)
  have E := rare_trunc H L R hd de ht
  have J := min_le_right (e/2) ((Q L (start e)-20*e^((9:ℝ)/4))/2)
  change d ≤ _ at J
  linarith
lemma defect_at_exit {d : ℝ} (hd : 0 < d) {z : Pt}
    (hz : z ∈ C d true ∧ (rr z = d ∨ rr z=1/2 ∨ facet z ∨ true=true ∧ (xx z=0 ∨ yy z=0))) :
    -3*d-40*h z ≤ defect L z := by
  have r := hd.trans_le hz.1.1
  have hc := hz.1.2.2.1
  have ht := hz.1.2.1.trans (show (1/2:ℝ) ≤ 1 by norm_num)
  have hh := (h_bounds r hc).1
  have h0 : 0 ≤ h z := (by positivity : 0 ≤ rr z^((9:ℝ)/4)/4).trans hh
  have H' := (abs_le.mp (L.defect_bound r hc ht)).1
  rcases hz.2 with he|he|he|he
  · linarith
  · have K := cap_h he hc; linarith
  · rw [L.defect_facet r hc ht he]; linarith
  · rcases he.2 with hx|hy
    · rw [L.defect_x r hc ht hx]; linarith
    · rw [L.defect_y r hc ht hy]; linarith
include H in
lemma sector_lower (R : Restart (M:=M) L) {d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (ht : e ≤ 1/4) (hde : d ≤ e/2) :
    e/60000 - 3*d - 40*e^((9:ℝ)/4) ≤ defect L (start e) := by
  have de : d < e := hde.trans_lt (by linarith)
  have hp := start_mem de he (ht.trans_lt (by norm_num)) true
  let p := start e
  let S := D d true
  let T := ball p (e/16)
  let μ := exitLaw M p S
  let ν := occ M p S
  let ν₀ := occ M p T
  have hS : IsOpen S := D_open d true
  have kS : IsCompact (closure S) := D_cmp hd.le true
  letI : IsProbabilityMeasure μ := H.exit_prob p S hS kS hp
  letI : IsFiniteMeasure ν₀ := H.occ_finite p T (ball_open p _) (ball_cmp p (by positivity)) (ball_center p (by positivity))
  have hg := H.dynkin p S {z | 0 < rr z} g hS kS hp (isOpen_lt continuous_const ctR) (D_pos hd true) g_smooth
  have hh := int_h_bound H hd hp
  have hiF : Integrable (F L) μ := exit_f_int H L hd hp
  have hiQ : Integrable (Q L) μ := exit_q_int H L hd hp
  have hgI : Integrable g μ := hg.1
  have hiV : Integrable (defect L) μ := (hiF.sub hg.1).add (hiQ.div_const 2)
  have step : defect L p = (∫ z, defect L z ∂μ) + (∫ z, lap g z ∂ν)/2 := by
    unfold defect
    have I1 := integral_add (hiF.sub hgI) (hiQ.div_const 2)
    simp only [Pi.sub_apply] at I1
    rw [I1,integral_sub hiF hgI,integral_div,
      show (∫ z, F L z ∂μ) = F L p from D_restart L R hd.le hp 3,
      show (∫ z, Q L z ∂μ) = Q L p from D_restart L R hd.le hp 5]
    linarith [hg.2.2]
  have iLower : -3*d-40*h p ≤ ∫ z, defect L z ∂μ := by
    have K := integral_mono_ae ((integrable_const (-3*d)).sub (hh.1.const_mul 40)) hiV
      ((exit_bound H hd hp).mono (fun z hz => defect_at_exit L hd hz))
    simp only [Pi.sub_apply] at K
    rw [integral_sub (integrable_const _) (hh.1.const_mul 40),integral_const,probReal_univ,one_smul,integral_const_mul] at K
    linarith [hh.2]
  have hnon : 0 ≤ᵐ[ν] lap g :=
    (H.occ_inside p S hS kS hp).mono (fun z hz => by
      have rp := hd.trans hz.1
      have pos := hz.2.2.2.resolve_left (by decide)
      rw [lap_g rp]
      exact div_nonneg (mul_nonneg pos.1.le pos.2.le) (pow_nonneg rp.le _))
  have hle : ν₀ ≤ ν := H.occ_mono p T S (ball_open p _) hS (ball_cmp p (by positivity)) kS
    (ball_center p (by positivity)) (small_ball_sub he ht hde)
  have M1 := integral_mono_measure hle hnon hg.2.1
  have M2 := integral_mono_ae (integrable_const (144/(4913*e))) (hg.2.1.mono_measure hle)
      ((H.occ_inside p T (ball_open p _) (ball_cmp p (by positivity)) (ball_center p (by positivity))).mono
        (fun z hz => small_ball_lap he hz))
  rw [integral_const,smul_eq_mul,show ν₀.real univ = (e/16)^2/3 from ball_occ H p (by positivity)] at M2
  have K : e/60000 ≤ (e/16)^2/3 * (144/(4913*e))/2 := by
    field_simp
    <;> nlinarith
  have H' := (h_bounds (p:=p) he ⟨hp.2.2.1.1.le,hp.2.2.1.2.le⟩).2
  change h p ≤ e^((9:ℝ)/4) at H'
  linarith [step,M1,M2,K,iLower,H']
include H in
lemma sector (R : Restart (M:=M) L) {e : ℝ} (he : 0 < e) (ht : e ≤ 1/4) :
    e/60000-50*e^((9:ℝ)/4) ≤ F L (start e)-g (start e) := by
  have qbound := rare H L R he (ht.trans_lt (by norm_num))
  have bound : e/60000-40*e^((9:ℝ)/4) ≤ defect L (start e) := by
    by_contra! hh
    let d := min (e/2) ((e/60000-40*e^((9:ℝ)/4)-defect L (start e))/6)
    have hd : 0 < d := lt_min (by positivity) (by linarith)
    have d1 : d ≤ e/2 := min_le_left _ _
    have d2 : d ≤ (e/60000-40*e^((9:ℝ)/4)-defect L (start e))/6 := min_le_right _ _
    linarith [sector_lower H L R hd he ht d1]
  unfold defect at bound
  linarith
end BrownVertex
