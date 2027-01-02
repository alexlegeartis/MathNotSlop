import Iterate
import Mathlib.Topology.MetricSpace.Cauchy
open Filter Set Topology
namespace Dar
noncomputable section
/-- Pointwise limit, with an arbitrary default reserved for nonconvergent points. -/
def lim (g : ℝ→ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ t : ℝ, Tendsto (fun n : ℕ=>iter g n x) atTop (𝓝 t) then h.choose else 0
lemma lim_tendsto {g : ℝ→ℝ} (hu : ∀ δ>0,UCauchy g δ) {x : ℝ} (hx : 0<x) :
    Tendsto (fun n : ℕ=>iter g n x) atTop (𝓝 (lim g x)) := by
  classical
  have H : CauchySeq (fun n : ℕ=>iter g n x) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε=>?_
    obtain ⟨N,hN⟩ := hu x hx (ε/2) (by positivity)
    exact ⟨N,fun m hm n hn=>by rw [Real.dist_eq]; exact (hN n hn m hm x le_rfl).trans_lt (by linarith)⟩
  have E := cauchySeq_tendsto_of_complete H
  unfold lim
  rw [dif_pos E]
  exact E.choose_spec
lemma lim_uniform {g : ℝ→ℝ} (hu : ∀ δ>0,UCauchy g δ) {δ : ℝ} (hδ : 0<δ) :
    TendstoUniformlyOn (iter g) (lim g) atTop (Ici δ) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε=>?_
  obtain ⟨N,hN⟩ := hu δ hδ (ε/2) (by positivity)
  filter_upwards [eventually_ge_atTop N] with n hn x hx
  rw [Real.dist_eq]
  have H := ((lim_tendsto hu (hδ.trans_le hx)).sub_const (iter g n x)).abs
  exact (le_of_tendsto H ((eventually_ge_atTop N).mono (fun m hm=>hN n hn m hm x hx))).trans_lt (by linarith)
lemma lim_bound {g : ℝ→ℝ} {B : ℝ} (hg : Bounded g B) (hu : ∀ δ>0,UCauchy g δ) :
    Bounded (lim g) B := fun x hx=>le_of_tendsto' (lim_tendsto hu hx).abs (fun n=>iter_bound hg n x hx)
lemma lim_lower {g : ℝ→ℝ} {B m : ℝ} (hg : Bounded g B) (hm : ∀ x>0,m≤g x)
    (hu : ∀ δ>0,UCauchy g δ) : ∀ x>0,m≤lim g x :=
  fun x hx=>ge_of_tendsto' (lim_tendsto hu hx) (fun n=>iter_lower hg hm n x hx)
lemma lim_cont {g : ℝ→ℝ} {B : ℝ} (hg : Bounded g B) (hc : ContinuousOn g (Ioi 0))
    (hu : ∀ δ>0,UCauchy g δ) : ContinuousOn (lim g) (Ioi 0) := by
  have H : TendstoLocallyUniformlyOn (iter g) (lim g) atTop (Ioi 0) := by
    refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε hε x hx=>?_
    have hδ : 0<x/2 := by exact half_pos hx
    refine ⟨Ici (x/2),mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (by linarith : x/2<x)),?_⟩
    exact (Metric.tendstoUniformlyOn_iff.mp (lim_uniform hu hδ)) ε hε
  exact H.continuousOn (Frequently.of_forall (iter_cont hg hc))
lemma lim_harmonic {g : ℝ→ℝ} {B : ℝ} (hg : Bounded g B) (hu : ∀ δ>0,UCauchy g δ)
    {x : ℝ} (hx : 0<x) : K (lim g) x=lim g x := by
  have H : Tendsto (fun n : ℕ=>K (iter g n) x) atTop (𝓝 (K (lim g) x)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε=>?_
    have U := Metric.tendstoUniformlyOn_iff.mp (lim_uniform hu hx) (ε/2) (by positivity)
    filter_upwards [U] with n hn
    rw [Real.dist_eq]
    refine (K_diff (iter_bound hg n) (lim_bound hg hu) hx fun k=>?_).trans_lt (by linarith : ε/2<ε)
    have Hk : x≤jump x k := by nlinarith [jump_min hx k]
    have E := hn _ Hk
    rw [Real.dist_eq,abs_sub_comm] at E
    exact E.le
  have H' : Tendsto (fun n : ℕ=>K (iter g n) x) atTop (𝓝 (lim g x)) := by
    simpa only [Function.comp_def,iter_succ] using (lim_tendsto hu hx).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique H H'
lemma lim_dist {g h : ℝ→ℝ} {B C D : ℝ} (hg : Bounded g B) (hh : Bounded h C)
    (hu : ∀ δ>0,UCauchy g δ) (hv : ∀ δ>0,UCauchy h δ)
    (hd : ∀ x>0,|g x-h x|≤D) {x : ℝ} (hx : 0<x) : |lim g x-lim h x|≤D := by
  exact le_of_tendsto' ((lim_tendsto hu hx).sub (lim_tendsto hv hx)).abs (fun n=>iter_contract hg hh hd n x hx)
lemma lim_defect {g : ℝ→ℝ} {B A : ℝ} (hg : Bounded g B) (hA : 0≤A)
    (hd : ∀ x≥2,|K g x-g x|≤A/Real.log x) {x : ℝ} (hx : 2≤x) :
    |lim g x-g x|≤2*A/Real.log x := by
  have hu : ∀ δ>0,UCauchy g δ := fun _ hδ=>iter_cauchy_defect hg hA hδ hd
  have H := ((lim_tendsto hu (by linarith : 0<x)).sub_const (g x)).abs
  apply le_of_tendsto' H
  intro n
  simpa only [iter_zero,pow_zero,mul_one] using iter_tail_large hg hA hd hx (Nat.zero_le n)
end
end Dar
