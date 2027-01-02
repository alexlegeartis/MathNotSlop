import Limit
import Phase
import Approx
open Filter Set Topology
namespace Dar
noncomputable section
lemma seed_approx_bound {ψ φ : ℝ→ℝ} {B ε : ℝ} (hb : ∀ s,|ψ s|≤B)
    (h : ∀ s,|ψ s-φ s|≤ε) : ∀ s,|φ s|≤B+ε := by
  intro s
  calc
    |φ s|=|ψ s+(φ s-ψ s)| := by congr 1; ring
    _ ≤ |ψ s|+|φ s-ψ s| := abs_add_le _ _
    _ ≤ B+ε := add_le_add (hb s) (by rw [abs_sub_comm]; exact h s)
lemma seed_lip_cauchy {ψ : ℝ→ℝ} {L : NNReal} {B : ℝ} (hp : Function.Periodic ψ 1)
    (hl : LipschitzWith L ψ) (hb : ∀ s,|ψ s|≤B) {δ : ℝ} (hδ : 0<δ) :
    UCauchy (seed ψ) δ := iter_cauchy_defect (seed_bound hb) (div_nonneg (by positivity) log_two_pos.le)
      hδ (fun x hx=>seed_defect hp hl hb hx)
lemma seed_cauchy {ψ : ℝ→ℝ} {B : ℝ} (hp : Function.Periodic ψ 1) (hc : Continuous ψ)
    (hb : ∀ s,|ψ s|≤B) {δ : ℝ} (hδ : 0<δ) : UCauchy (seed ψ) δ := by
  intro ε hε
  obtain ⟨φ,L,hφ,hL,hgap⟩ := PeriodSupport.approx_period hp hc (show 0<ε/4 by positivity)
  have hb' := seed_approx_bound hb hgap
  obtain ⟨N,hN⟩ := seed_lip_cauchy hφ hL hb' hδ (ε/2) (by positivity)
  refine ⟨N,fun n hn m hm x hx=>?_⟩
  have hx0 : 0<x := hδ.trans_le hx
  have H := fun k=>iter_contract (seed_bound hb) (seed_bound hb') (fun y _=>hgap (phase y)) k x hx0
  have H1 := H n
  have H2 := H m
  rw [abs_sub_comm] at H1
  calc
    _ = |(iter (seed ψ) m x-iter (seed φ) m x)+(iter (seed φ) m x-iter (seed φ) n x)+
          (iter (seed φ) n x-iter (seed ψ) n x)| := by congr 1; ring
    _ ≤ |iter (seed ψ) m x-iter (seed φ) m x|+|iter (seed φ) m x-iter (seed φ) n x|+
          |iter (seed φ) n x-iter (seed ψ) n x| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
    _ ≤ ε/4+ε/2+ε/4 := add_le_add (add_le_add H2 (hN n hn m hm x hx)) H1
    _ = ε := by ring
/-- The actual harmonic factor constructed for a prescribed periodic function. -/
def factor (ψ : ℝ→ℝ) := lim (seed ψ)
lemma factor_tendsto {ψ : ℝ→ℝ} {B : ℝ} (hp : Function.Periodic ψ 1) (hc : Continuous ψ)
    (hb : ∀ s,|ψ s|≤B) {x : ℝ} (hx : 0<x) :
    Tendsto (fun n : ℕ=>iter (seed ψ) n x) atTop (𝓝 (factor ψ x)) :=
  lim_tendsto (fun _=>seed_cauchy hp hc hb) hx
lemma factor_cont {ψ : ℝ→ℝ} {B : ℝ} (hp : Function.Periodic ψ 1) (hc : Continuous ψ)
    (hb : ∀ s,|ψ s|≤B) : ContinuousOn (factor ψ) (Ioi 0) :=
  lim_cont (seed_bound hb) (seed_cont hc).continuousOn (fun _=>seed_cauchy hp hc hb)
lemma factor_bound {ψ : ℝ→ℝ} {B : ℝ} (hp : Function.Periodic ψ 1) (hc : Continuous ψ)
    (hb : ∀ s,|ψ s|≤B) : Bounded (factor ψ) B :=
  lim_bound (seed_bound hb) (fun _=>seed_cauchy hp hc hb)
lemma factor_lower {ψ : ℝ→ℝ} {B m : ℝ} (hp : Function.Periodic ψ 1) (hc : Continuous ψ)
    (hb : ∀ s,|ψ s|≤B) (hm : ∀ s,m≤ψ s) : ∀ x>0,m≤factor ψ x :=
  lim_lower (seed_bound hb) (fun y _=>hm (phase y)) (fun _=>seed_cauchy hp hc hb)
lemma factor_harmonic {ψ : ℝ→ℝ} {B : ℝ} (hp : Function.Periodic ψ 1) (hc : Continuous ψ)
    (hb : ∀ s,|ψ s|≤B) {x : ℝ} (hx : 0<x) : K (factor ψ) x=factor ψ x :=
  lim_harmonic (seed_bound hb) (fun _=>seed_cauchy hp hc hb) hx
lemma factor_dist {ψ φ : ℝ→ℝ} {B C ε : ℝ} (hp : Function.Periodic ψ 1) (hc : Continuous ψ)
    (hb : ∀ s,|ψ s|≤B) (hφ : Function.Periodic φ 1) (hφc : Continuous φ)
    (hb' : ∀ s,|φ s|≤C) (hgap : ∀ s,|ψ s-φ s|≤ε) {x : ℝ} (hx : 0<x) :
    |factor ψ x-factor φ x|≤ε :=
  lim_dist (seed_bound hb) (seed_bound hb') (fun _=>seed_cauchy hp hc hb)
    (fun _=>seed_cauchy hφ hφc hb') (fun y _=>hgap (phase y)) hx
lemma factor_lip_error {ψ : ℝ→ℝ} {L : NNReal} {B : ℝ} (hp : Function.Periodic ψ 1)
    (hl : LipschitzWith L ψ) (hb : ∀ s,|ψ s|≤B) {x : ℝ} (hx : 2≤x) :
    |factor ψ x-seed ψ x|≤2*(2*(L:ℝ)/Real.log 2)/Real.log x :=
  lim_defect (seed_bound hb) (div_nonneg (by positivity) log_two_pos.le)
    (fun y hy=>seed_defect hp hl hb hy) hx
lemma factor_profile {ψ : ℝ→ℝ} {B : ℝ} (hp : Function.Periodic ψ 1) (hc : Continuous ψ)
    (hb : ∀ s,|ψ s|≤B) : Tendsto (fun x=>factor ψ x-seed ψ x) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε=>?_
  obtain ⟨φ,L,hφ,hL,hgap⟩ := PeriodSupport.approx_period hp hc (show 0<ε/4 by positivity)
  have B' := seed_approx_bound hb hgap
  have ht : Tendsto (fun x : ℝ=>2*(2*(L:ℝ)/Real.log 2)/Real.log x) atTop (𝓝 0) :=
    by simpa [Function.comp_def,div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (2*(2*(L:ℝ)/Real.log 2))
  filter_upwards [eventually_ge_atTop (2:ℝ),ht.eventually (gt_mem_nhds (show 0<ε/4 by positivity))] with x hx htail
  have H1 := factor_dist hp hc hb hφ hL.continuous B' hgap (by linarith : 0<x)
  have H2 := factor_lip_error hφ hL B' hx
  have H3 : |seed φ x-seed ψ x|≤ε/4 := by rw [abs_sub_comm]; exact hgap (phase x)
  rw [Real.dist_eq,sub_zero]
  calc
    _ = |(factor ψ x-factor φ x)+(factor φ x-seed φ x)+(seed φ x-seed ψ x)| := by congr 1; ring
    _ ≤ |factor ψ x-factor φ x|+|factor φ x-seed φ x|+|seed φ x-seed ψ x| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
    _ ≤ ε/4+2*(2*(L:ℝ)/Real.log 2)/Real.log x+ε/4 := add_le_add (add_le_add H1 H2) H3
    _ < ε := by linarith
end
end Dar
