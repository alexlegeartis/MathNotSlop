import CurveLimit
import Shape
import Optima
import Stability

noncomputable section
open Filter Set
open scoped Topology
namespace PairSampling

lemma dustRaw_pos {c:ℝ} (hc:0<c) : 0<dustRaw c := by
  rw [dust_raw_formula hc]; unfold dustPref; exact mul_pos (by positivity) (moment_pos _ _ hc)
lemma dustRaw_lt_one {c:ℝ} (hc:0<c) : dustRaw c<1 := by
  unfold dustRaw; rw [dustWin_moment hc]
  have h: c^2/(1+c^2)<1:=(div_lt_one (by positivity)).mpr (by linarith)
  exact (sub_lt_self _ (mul_pos (sq_pos_of_pos hc) (moment_pos dustBase 1 hc))).trans h
lemma sqrt_index_atTop : Tendsto (fun n:ℕ=>Real.sqrt ((n+1:ℕ):ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 (fun b=>(eventually_ge_atTop b).mono (fun n hn=>by omega))))
lemma scaledR_eventually_gt_one {c:ℝ} (hc:0<c) : ∀ᶠ n:ℕ in atTop,1<c*Real.sqrt (n+1:ℕ) :=
  (sqrt_index_atTop.const_mul_atTop hc).eventually (eventually_gt_atTop 1)

-- Exact supremum over all finite or countable discrete probability laws;
-- no law attains it. Approximants are actual finite-alphabet source laws.
theorem universal_maximum (gamma:GammaPrior) (poisson:PoissonRacePrior) :
    ∃ c:ℝ,0<c ∧ 0<dustRaw c ∧ dustRaw c<1 ∧
      (∀ d,0<d → dustRaw d≤dustRaw c) ∧
      (∀ p y:Dist,RaceSpec (squareDist p) y → discrepancy (squareDist p) y<dustRaw c) ∧
      (∀ ε:ℝ,0<ε → ∃ n:ℕ,∃ r:ℝ,∃ hr:0<r,1<r ∧ ∃ y:Dist,
          RaceSpec (squareDist (shapeDist (n+1) r hr)) y ∧ dustRaw c-ε<discrepancy (squareDist (shapeDist (n+1) r hr)) y) := by
  obtain ⟨c,hc,hmax,huniq,hl,hr⟩:=dust_unique
  refine ⟨c,hc,dustRaw_pos hc,dustRaw_lt_one hc,hmax,?_,?_⟩
  · intro p y spec
    let w:=squareDist p
    by_cases h0:discrepancy w y=0
    · rw [show discrepancy (squareDist p) y=0 from h0]; exact dustRaw_pos hc
    · have hpos:0<discrepancy w y:=lt_of_le_of_ne (discrepancy_nonneg w y) (Ne.symm h0)
      obtain ⟨hb,hb1⟩:=pos_group_mass_bounds spec hpos
      let B:=positiveGroup w y
      have ha:=positive_compl_mass w B hb1
      have H:=dust_compare gamma spec B hb hb1
      exact H.trans_le (hmax _ (div_pos (Real.sqrt_pos.mpr hb) (Real.sqrt_pos.mpr ha)))
  · intro ε hε
    have H := (scaledCurve_limit gamma hc).eventually (Ioi_mem_nhds (show dustRaw c-ε<dustRaw c by linarith))
    obtain ⟨n,hn,hrn⟩:=(H.and (scaledR_eventually_gt_one hc)).exists
    let r:=c*Real.sqrt (n+1:ℕ)
    have hr0:0<r:=by linarith
    let p:=shapeDist (n+1) r hr0
    obtain ⟨Y,hY⟩:=poisson (squareDist p) (square_valid p)
    have HD:=shape_discrepancy gamma (n+1) (by omega) hrn hY
    exact ⟨n,r,hr0,hrn,Y,hY,by rw [HD]; exact hn⟩

-- All maximizing finite parameters have the claimed asymptotic scale.
-- n denotes n+1 small colors here, so no artificial n=0 denominator.
def maxValue (r:ℕ→ℝ) (n:ℕ) : ℝ := finiteRaw (n+1) (r n)
def maxScale (r:ℕ→ℝ) (n:ℕ) : ℝ := r n/Real.sqrt (n+1:ℕ)
lemma maxScale_pos {r:ℕ→ℝ} (hr:∀n,1<r n) (n:ℕ) : 0<maxScale r n := by unfold maxScale; exact div_pos (by linarith [hr n]) (Real.sqrt_pos.mpr (by positivity))
lemma scaleCurve_eq (r:ℕ→ℝ) (n:ℕ) : scaledCurve (maxScale r n) n=maxValue r n:=by
  unfold scaledCurve maxScale maxValue; rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by positivity : 0<((n+1:ℕ):ℝ))).ne']
lemma maxValue_strict (gamma:GammaPrior) {r:ℕ→ℝ} (hr:∀n,1<r n)
    (hmax:∀ n s,1<s → finiteRaw (n+1) s≤maxValue r n) : StrictMono (maxValue r) := by
  intro n k hnk
  let c:=maxScale r n
  have hc:=maxScale_pos hr n
  have H := scaledCurve_strictMono gamma hc hnk
  have hrk:1<c*Real.sqrt (k+1:ℕ) := by
    have hs:Real.sqrt ((n+1:ℕ):ℝ)<Real.sqrt ((k+1:ℕ):ℝ):=Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast Nat.succ_lt_succ hnk)
    have H': c*Real.sqrt (n+1:ℕ)<c*Real.sqrt (k+1:ℕ):=mul_lt_mul_of_pos_left hs hc
    have he:c*Real.sqrt (n+1:ℕ)=r n:=by unfold c maxScale; field_simp [(Real.sqrt_pos.mpr (by positivity : 0<((n+1:ℕ):ℝ))).ne']
    rw [he] at H'; exact (hr n).trans H'
  rw [scaleCurve_eq] at H
  exact H.trans_le (hmax k _ hrk)

theorem maximizing_scale (gamma:GammaPrior) {r:ℕ→ℝ} (hr:∀n,1<r n)
    (hmax:∀ n s,1<s → finiteRaw (n+1) s≤maxValue r n) {c:ℝ} (hc:0<c)
    (hdmax:∀ d,0<d → dustRaw d≤dustRaw c) (huniq:∀ d,0<d → dustRaw d=dustRaw c → d=c)
    (hl:StrictMonoOn dustRaw (Ioo 0 c)) (hh:StrictAntiOn dustRaw (Ioi c)) :
    StrictMono (maxValue r) ∧ Tendsto (maxValue r) atTop (𝓝 (dustRaw c)) ∧
    Tendsto (maxScale r) atTop (𝓝 c) ∧
    Tendsto (fun n:ℕ=>Real.sqrt (n+1:ℕ)*shapeP (n+1) (r n) 0) atTop (𝓝 c) := by
  have hv : Tendsto (maxValue r) atTop (𝓝 (dustRaw c)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (scaledCurve_limit gamma hc) tendsto_const_nhds
    · filter_upwards [scaledR_eventually_gt_one hc] with n hn; exact hmax n _ hn
    · exact Eventually.of_forall (fun n=>by rw [←scaleCurve_eq r n]; exact (scaledCurve_le_dust gamma (maxScale_pos hr n) n).trans (hdmax _ (maxScale_pos hr n)))
  have hf : Tendsto (fun n=>dustRaw (maxScale r n)) atTop (𝓝 (dustRaw c)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hv tendsto_const_nhds
    · exact Eventually.of_forall (fun n=>by rw [←scaleCurve_eq r n]; exact scaledCurve_le_dust gamma (maxScale_pos hr n) n)
    · exact Eventually.of_forall (fun n=>hdmax _ (maxScale_pos hr n))
  have hs : Tendsto (maxScale r) atTop (𝓝 c) := peakStability hc hl hh
    (fun t ht hne=>lt_of_le_of_ne (hdmax t ht) (fun he=>hne (huniq t ht he))) (maxScale_pos hr) hf
  have hs0 : Tendsto (fun n=>maxScale r n/Real.sqrt (n+1:ℕ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hs.mul (tendsto_inv_atTop_zero.comp sqrt_index_atTop)
  have H := hs.div (hs0.const_add 1) (by norm_num : (1:ℝ)+0≠0)
  simp only [add_zero,div_one] at H
  have H' : Tendsto (fun n:ℕ=>Real.sqrt (n+1:ℕ)*shapeP (n+1) (r n) 0) atTop (𝓝 c) := H.congr (fun n=>by
    change (r n/Real.sqrt (n+1:ℕ))/(1+(r n/Real.sqrt (n+1:ℕ))/Real.sqrt (n+1:ℕ))=Real.sqrt (n+1:ℕ)*shapeP (n+1) (r n) 0
    unfold shapeP; rw [if_pos rfl]
    have hsn:0<Real.sqrt (n+1:ℕ):=Real.sqrt_pos.mpr (by positivity)
    have hN:0<((n+1:ℕ):ℝ):=by positivity
    have hr0:0<r n:=by linarith [hr n]
    have hinner : r n/Real.sqrt (n+1:ℕ)/Real.sqrt (n+1:ℕ)=r n/((n+1:ℕ):ℝ):=by
      rw [div_div,←sq,Real.sq_sqrt hN.le]
    rw [hinner]
    have he : 1+r n/((n+1:ℕ):ℝ) = (r n+((n+1:ℕ):ℝ))/((n+1:ℕ):ℝ):=by field_simp [hN.ne'] <;> ring
    rw [he]
    field_simp [hsn.ne',hN.ne',show r n+(n+1:ℕ)≠0 by positivity] <;> nlinarith [Real.sq_sqrt hN.le])
  exact ⟨maxValue_strict gamma hr hmax,hv,hs,H'⟩
end PairSampling
