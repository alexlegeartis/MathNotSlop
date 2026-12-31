import Model

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology BigOperators ENNReal
namespace Pickands

lemma h_exp_general (γ u v:ℝ) (huv:u≠v):
    h (g γ u) (g γ v)=2*(γ*min u v+Real.log (g γ |v-u|))-
      Real.log (g γ u)-Real.log (g γ v):=by
  rcases lt_or_gt_of_ne huv with hh | hh
  · rw [min_eq_left hh.le,abs_of_pos (sub_pos.mpr hh),h_exp hh]
  · rw [h_symm (g γ u) (g γ v),min_eq_right hh.le,abs_of_neg (sub_neg.mpr hh),neg_sub,h_exp hh]
    ring

def exKernel (γ a b c:ℝ):ℝ := h (g γ (mid a b c-low a b c)) (g γ (high a b c-low a b c))
lemma ex_swap12 (γ a b c:ℝ):exKernel γ a b c=exKernel γ b a c:=by
  simp [exKernel,mid,low,high,min_left_comm,max_left_comm,add_comm]
lemma ex_swap23 (γ a b c:ℝ):exKernel γ a b c=exKernel γ a c b:=by
  simp [exKernel,mid,low,high,min_comm,max_comm,add_right_comm]

lemma K_exp_ord_bridge (γ a b c:ℝ) (hab:a<b) (hbc:b<c):
    K (g γ a) (g γ b) (g γ c)=exKernel γ a b c:=by
  rw [exKernel,mid_ord hab.le hbc.le,low_ord hab.le hbc.le,high_ord hab.le hbc.le]
  exact K_exp_excess hab hbc

theorem K_exp_general (γ a b c:ℝ) (hab:a≠b) (hac:a≠c) (hbc:b≠c):
    K (g γ a) (g γ b) (g γ c)=exKernel γ a b c:=by
  rcases lt_or_gt_of_ne hab with hab' | hba
  · rcases lt_or_gt_of_ne hbc with hbc' | hcb
    · exact K_exp_ord_bridge γ a b c hab' hbc'
    · rcases lt_or_gt_of_ne hac with hac' | hca
      · rw [K_swap23,ex_swap23]
        exact K_exp_ord_bridge γ a c b hac' hcb
      · rw [K_swap23,K_swap12,ex_swap23,ex_swap12]
        exact K_exp_ord_bridge γ c a b hca hab'
  · rcases lt_or_gt_of_ne hac with hac' | hca
    · rw [K_swap12,ex_swap12]
      exact K_exp_ord_bridge γ b a c hba hac'
    · rcases lt_or_gt_of_ne hbc with hbc' | hcb
      · rw [K_swap12,K_swap23,ex_swap12,ex_swap23]
        exact K_exp_ord_bridge γ b c a hbc' hca
      · rw [K_swap12,K_swap23,K_swap12,ex_swap12,ex_swap23,ex_swap12]
        exact K_exp_ord_bridge γ c b a hcb hba

lemma pairOrder_kernel (γ a b:ℝ):
    h (g γ (pairOrder a b).1) (g γ (pairOrder a b).2)=h (g γ a) (g γ b):=by
  rcases le_total a b with hh | hh
  · simp [pairOrder,min_eq_left hh,max_eq_right hh]
  · simp only [pairOrder,min_eq_right hh,max_eq_left hh]
    exact h_symm _ _

def logg (γ:ℝ):ℝ→ℝ:=fun s=>Real.log (g γ s)
lemma measurable_logg (γ:ℝ):Measurable (logg γ):=Real.measurable_log.comp (measurable_g γ)

lemma rem_L2 (E:KnownExp):L2 (expLaw 1) Remainder :=
  (E.exp_id_L2 1 (by norm_num)).add E.exp_log_L2.abs

theorem logg_L2 (E:KnownExp) (γ:ℝ):L2 (expLaw 1) (logg γ):=by
  letI := E.prob 1 (by norm_num)
  let B : ℝ→ℝ := fun s=>2* |γ| *s+2*abs (Real.log |γ|)+|Real.log s|
  have hB:L2 (expLaw 1) B:=
    (((E.exp_id_L2 1 (by norm_num)).smul (2*|γ|)).add
      (L2.const (expLaw 1) (2*abs (Real.log |γ|)))).add E.exp_log_L2.abs
  apply L2.bound (measurable_logg γ).aestronglyMeasurable hB
  filter_upwards [E.positive 1 (by norm_num)] with s hs
  exact log_g_abs_bound γ hs

def pairF {n:ℕ} (γ:ℝ) (i j:Fin n) (x:Sample n):ℝ :=h (g γ (x i)) (g γ (x j))
def tripleF {n:ℕ} (γ:ℝ) (i j k:Fin n) (x:Sample n):ℝ :=K (g γ (x i)) (g γ (x j)) (g γ (x k))
lemma pairF_meas {n:ℕ} (γ:ℝ) (i j:Fin n):Measurable (pairF γ i j):=
  measurable_h.comp (((measurable_g γ).comp (measurable_pi_apply i)).prodMk
    ((measurable_g γ).comp (measurable_pi_apply j)))
lemma tripleF_meas {n:ℕ} (γ:ℝ) (i j k:Fin n):Measurable (tripleF γ i j k):=
  measurable_K.comp (((measurable_g γ).comp (measurable_pi_apply i)).prodMk
    (((measurable_g γ).comp (measurable_pi_apply j)).prodMk
      ((measurable_g γ).comp (measurable_pi_apply k))))

/-- Every pair kernel is globally unbiased and square-integrable. The
specific GP logarithm integrability and mean cancellation are proved;
only pure exponential minimum/gap laws and elementary moments are used. -/
theorem pair_kernel (E:KnownExp) {n:ℕ} (γ:ℝ) {i j:Fin n} (hij:i≠j):
    L2 (expSample n) (pairF γ i j) ∧ mean (expSample n) (pairF γ i j)=γ:=by
  let μ:=expSample n
  let l:=logg γ
  let a : Sample n→ℝ := fun x=>l (x i)
  let b : Sample n→ℝ := fun x=>l (x j)
  let c : Sample n→ℝ := fun x=>l |x j-x i|
  let m : Sample n→ℝ := fun x=>min (x i) (x j)
  have hmMeas:Measurable m:=(measurable_pi_apply i).min (measurable_pi_apply j)
  have hcMeas:Measurable (fun x:Sample n=>|x j-x i|):=by fun_prop
  have hl:=logg_L2 E γ
  have ha:L2 μ a:=(L2.map_iff (measurable_pi_apply i) (measurable_logg γ) (E.coord n i)).mpr hl
  have hb:L2 μ b:=(L2.map_iff (measurable_pi_apply j) (measurable_logg γ) (E.coord n j)).mpr hl
  have hc:L2 μ c:=(L2.map_iff hcMeas (measurable_logg γ) (E.gap_pair n i j hij)).mpr hl
  have hm:L2 μ m:=(L2.map_iff hmMeas measurable_id (E.min_pair n i j hij)).mpr
    (E.exp_id_L2 2 (by norm_num))
  have he : pairF γ i j =ᵐ[μ] (fun x=>2*(γ*m x+c x)-a x-b x):=by
    filter_upwards [E.pos_distinct n] with x hx
    exact h_exp_general γ (x i) (x j) (hx.2 i j hij)
  have hm' := (hm.smul γ).add hc
  have hm'' := hm'.smul 2
  have hs := hm''.sub ha
  have hsum := hs.sub hb
  constructor
  · exact hsum.congr he.symm
  · have haE:mean μ a=mean (expLaw 1) l:=by
      simpa only [μ,a,l,Function.comp_def] using (mean_map (φ:=fun x:Sample n=>x i) (f:=logg γ) (measurable_pi_apply i) (measurable_logg γ) (E.coord n i))
    have hbE:mean μ b=mean (expLaw 1) l:=by
      simpa only [μ,b,l,Function.comp_def] using (mean_map (φ:=fun x:Sample n=>x j) (f:=logg γ) (measurable_pi_apply j) (measurable_logg γ) (E.coord n j))
    have hcE:mean μ c=mean (expLaw 1) l:=mean_map hcMeas (measurable_logg γ) (E.gap_pair n i j hij)
    have hmE:mean μ m=1/2:= (mean_map hmMeas measurable_id (E.min_pair n i j hij)).trans (E.exp_mean 2 (by norm_num))
    rw [mean_congr he,mean_sub hs.1 hb.1,mean_sub hm''.1 ha.1,mean_smul,mean_add (hm.smul γ).1 hc.1,
      mean_smul,haE,hbE,hcE,hmE]
    ring

/-- Equality of first and second moments of a triple kernel and pair
kernel follows from the actual exponential excess distribution and the
proved GP difference identity, for every real shape. -/
theorem triple_pair_moments (E:KnownExp) {n:ℕ} (γ:ℝ) {i j k:Fin n}
    (hij:i≠j) (hik:i≠k) (hjk:j≠k):
    L2 (expSample n) (tripleF γ i j k) ∧
    mean (expSample n) (tripleF γ i j k)=mean (expSample n) (pairF γ i j) ∧
    mean (expSample n) (fun x=>tripleF γ i j k x^2)=
      mean (expSample n) (fun x=>pairF γ i j x^2):=by
  let μ:=expSample n
  let p:Sample n→ℝ×ℝ:=fun x=>pairOrder (x i) (x j)
  let q:Sample n→ℝ×ℝ:=fun x=>tripleExcess (x i) (x j) (x k)
  let H:ℝ×ℝ→ℝ:=fun s=>h (g γ s.1) (g γ s.2)
  have hp:Measurable p:=by unfold p pairOrder; fun_prop
  have hq:Measurable q:=by
    simp only [q,tripleExcess,mid,low,high]
    fun_prop
  have hH:Measurable H:=measurable_h.comp (((measurable_g γ).comp measurable_fst).prodMk
    ((measurable_g γ).comp measurable_snd))
  have hp0 : pairF γ i j =ᵐ[μ] H∘p := ae_of_all _ (fun x=>(pairOrder_kernel γ (x i) (x j)).symm)
  have hq0 : tripleF γ i j k =ᵐ[μ] H∘q := by
    filter_upwards [E.pos_distinct n] with x hx
    exact K_exp_general γ (x i) (x j) (x k) (hx.2 i j hij) (hx.2 i k hik) (hx.2 j k hjk)
  have hlaw:Measure.map q μ=Measure.map p μ:=E.excess_triple n i j k hij hik hjk
  have hpair: L2 μ (H∘p):=(pair_kernel E γ hij).1.congr hp0
  have hmid:L2 (Measure.map p μ) H:=(L2.map_iff hp hH rfl).mp hpair
  have htrip:L2 μ (H∘q):=(L2.map_iff hq hH hlaw).mpr hmid
  refine ⟨htrip.congr hq0.symm,?_,?_⟩
  · rw [mean_congr hq0,mean_congr hp0,mean_map hq hH hlaw,mean_map hp hH rfl]
  · have h1:=hq0.fun_comp (fun t:ℝ=>t^2)
    have h2:=hp0.fun_comp (fun t:ℝ=>t^2)
    have hH2:Measurable (fun t=>H t^2):=hH.pow_const 2
    change mean μ ((fun t:ℝ=>t^2)∘tripleF γ i j k)=mean μ ((fun t:ℝ=>t^2)∘pairF γ i j)
    rw [mean_congr h1,mean_congr h2]
    exact (mean_map hq hH2 hlaw).trans (mean_map hp hH2 rfl).symm

theorem triple_kernel (E:KnownExp) {n:ℕ} (γ:ℝ) {i j k:Fin n}
    (hij:i≠j) (hik:i≠k) (hjk:j≠k):
    L2 (expSample n) (tripleF γ i j k) ∧ mean (expSample n) (tripleF γ i j k)=γ:=by
  have h:=triple_pair_moments E γ hij hik hjk
  exact ⟨h.1,h.2.1.trans (pair_kernel E γ hij).2⟩

#print axioms pair_kernel
#print axioms triple_pair_moments
#print axioms triple_kernel
end Pickands
