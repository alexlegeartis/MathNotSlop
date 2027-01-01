import Expansion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Real
noncomputable section
open Filter Topology Set MeasureTheory
namespace StudentMix

-- Truncated dominated convergence is a direct proof of the required
-- nonnegative Fatou obstruction: a positive mass of divergent integrands
-- is incompatible with a finite limiting integral.
lemma no_diverging_mass {μ:Measure ℝ} [IsFiniteMeasure μ]
    {f:ℕ→ℝ→ℝ} {S:Set ℝ} (hS:MeasurableSet S)
    (hf:∀ n,Measurable (f n)) (hi:∀ n,Integrable (f n) μ)
    (hn:∀ n x,0≤f n x)
    {b:ℝ} (hb:Tendsto (fun n=>∫ x,f n x ∂μ) atTop (𝓝 b))
    (hdiv:∀ x∈S,Tendsto (fun n=>f n x) atTop atTop):μ S=0:=by
  by_contra H
  have Hreal:0<μ.real S:=lt_of_le_of_ne measureReal_nonneg (Ne.symm (fun h=>H ((measureReal_eq_zero_iff (μ:=μ) (s:=S)).mp h)))
  let B:ℝ := (|b|+1)/μ.real S
  have Bpos:0<B:=div_pos (by positivity) Hreal
  let G:ℕ→ℝ→ℝ:=fun n=>S.indicator (fun x=>min (f n x) B)
  let g:ℝ→ℝ:=S.indicator (fun _=>B)
  have Gmeas:∀ n,Measurable (G n):=fun n=>( (hf n).min measurable_const).indicator hS
  have Gbound:∀ n x,‖G n x‖≤B:=by
    intro n x
    by_cases hx:x∈S
    · simp only [G,indicator_of_mem hx,Real.norm_eq_abs]
      rw [abs_of_nonneg (le_min (hn n x) Bpos.le)]
      exact min_le_right _ _
    · simp [G,indicator_of_notMem hx,Bpos.le]
  have Glam:∀ᵐ x ∂μ,Tendsto (fun n=>G n x) atTop (𝓝 (g x)):=by
    apply ae_of_all
    intro x
    by_cases hx:x∈S
    · have h := (hdiv x hx).eventually_ge_atTop B
      apply tendsto_const_nhds.congr'
      filter_upwards [h] with n hn'
      simp only [G,g,indicator_of_mem hx,min_eq_right hn']
    · simp [G,g,indicator_of_notMem hx]
  have HL:=tendsto_integral_of_dominated_convergence (fun _=>B)
    (fun n=>(Gmeas n).aestronglyMeasurable) (integrable_const B)
    (fun n=>ae_of_all μ (Gbound n)) Glam
  have Hg:∫ x,g x ∂μ=μ.real S*B:=by
    unfold g
    rw [integral_indicator_const B hS,smul_eq_mul]
  rw [Hg] at HL
  have Hle:∀ n,(∫ x,G n x ∂μ)≤∫ x,f n x ∂μ:=by
    intro n
    apply integral_mono_ae ((integrable_const B).mono' (Gmeas n).aestronglyMeasurable (ae_of_all μ (Gbound n))) (hi n)
    apply ae_of_all
    intro x
    by_cases hx:x∈S
    · simp only [G,indicator_of_mem hx]; exact min_le_left _ _
    · simp only [G,indicator_of_notMem hx]; exact hn n x
  have HC:=le_of_tendsto_of_tendsto' HL hb Hle
  have Hmul:μ.real S*B=|b|+1:=by unfold B; field_simp [Hreal.ne']
  rw [Hmul] at HC
  linarith [le_abs_self b]

-- A kernel normalized at its own order, with standard asymptotic data.
structure KernelData where
  k:ℝ→ℕ→ℝ
  D:ℝ→ℝ
  nonneg:∀ x n,0≤k x n
  measurable:∀ n,Measurable (fun x=>k x n)
  Dpos:∀ x,0<x→0<D x
  lead:∀ x,0<x→Tendsto (k x) atTop (𝓝 (D x))
  expand:∀ x,0<x→Nonempty (Expansion (k x))
  bounded:∀ L,0<L→∃ C:ℝ,0≤C∧∀ x∈Ioc 0 L,∀ n,k x n≤C

def KernelData.atLevel (K:KernelData) (L:ℝ) (x:ℝ) (n:ℕ):ℝ :=
  K.k x n*time n^(x-L)

lemma KernelData.level_nonneg (K:KernelData) (L x:ℝ) (n:ℕ):
    0≤K.atLevel L x n:=mul_nonneg (K.nonneg x n) (Real.rpow_nonneg (time_pos n).le _)
lemma KernelData.level_measurable (K:KernelData) (L:ℝ) (n:ℕ):
    Measurable (fun x=>K.atLevel L x n):=by
  unfold KernelData.atLevel
  exact (K.measurable n).mul ((Real.continuous_const_rpow (time_pos n).ne').comp (continuous_id.sub continuous_const)).measurable
lemma KernelData.level_same (K:KernelData) (L:ℝ) (n:ℕ):
    K.atLevel L L n=K.k L n:=by simp [KernelData.atLevel]
lemma KernelData.level_next (K:KernelData) (L x:ℝ) (n:ℕ):
    K.atLevel (L-1) x n=time n*K.atLevel L x n:=by
  unfold KernelData.atLevel
  rw [show x-(L-1)=x-L+1 by ring,Real.rpow_add (time_pos n),Real.rpow_one]
  ring

lemma KernelData.level_limit (K:KernelData) {L x:ℝ} (hx:0<x) (h:x≤L):
    Tendsto (K.atLevel L x) atTop (𝓝 (if x=L then K.D L else 0)):=by
  by_cases H:x=L
  · subst x
    rw [if_pos rfl]
    have he:K.atLevel L L=K.k L:=funext (K.level_same L)
    rw [he]
    exact K.lead L hx
  · have Hlt:x-L<0:=by exact sub_neg.mpr (lt_of_le_of_ne h H)
    have hlim: Tendsto (fun n=>K.k x n*time n^(x-L)) atTop (𝓝 (K.D x*0)):=
      (K.lead x hx).mul (power_low Hlt)
    rw [if_neg H]
    change Tendsto (fun n=>K.k x n*time n^(x-L)) atTop (𝓝 0)
    simpa only [mul_zero] using hlim

lemma KernelData.level_high (K:KernelData) {L x:ℝ} (hx:0<x) (h:L<x):
    Tendsto (K.atLevel L x) atTop atTop:=
  mul_high (K.Dpos x hx) (K.lead x hx) (power_high (sub_pos.mpr h))

def Contribution (K:KernelData) (μ:Measure ℝ) (L:ℝ):ℕ→ℝ :=
  fun n=>∫ x,K.atLevel L x n ∂μ

lemma support_le (K:KernelData) (μ:Measure ℝ) [IsFiniteMeasure μ]
    (L:ℝ) (hi:∀ n,Integrable (fun x=>K.atLevel L x n) μ)
    (hp:∀ᵐ x ∂μ,0<x) {b:ℝ} (h:Tendsto (Contribution K μ L) atTop (𝓝 b)):
    ∀ᵐ x ∂μ,x≤L:=by
  have hz:=no_diverging_mass (μ:=μ) (f:=fun n x=>K.atLevel L x n)
    (S:=Ioi (max L 0)) measurableSet_Ioi (K.level_measurable L) hi
    (fun n x=>K.level_nonneg L x n) h (fun x hx=>K.level_high
      ((le_max_right L 0).trans_lt hx) ((le_max_left L 0).trans_lt hx))
  have HH:∀ᵐ x ∂μ,x∉Ioi (max L 0):=by
    rw [ae_iff]
    have he:{x:ℝ | ¬ x∉ Ioi (max L 0)}=Ioi (max L 0):=by ext x; simp only [Set.mem_setOf_eq,not_not]
    rw [he]; exact hz
  filter_upwards [HH,hp] with x hm hx
  have Hm:x≤max L 0:=le_of_not_gt hm
  rcases max_cases L 0 with ⟨hl,he⟩|⟨hl,he⟩
  · simpa [hl] using Hm
  · rw [hl] at Hm; linarith

lemma contribution_limit (K:KernelData) (μ:Measure ℝ) [IsFiniteMeasure μ]
    {L:ℝ} (hL:0<L) (h:∀ᵐ x ∂μ,x∈Ioc 0 L):
    Tendsto (Contribution K μ L) atTop (𝓝 (μ.real {L}*K.D L)):=by
  obtain ⟨C,hC,hbound⟩:=K.bounded L hL
  let g:ℝ→ℝ:=({L}:Set ℝ).indicator (fun _=>K.D L)
  have Hbound:∀ n,∀ᵐ x ∂μ,‖K.atLevel L x n‖≤C:=by
    intro n
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (K.level_nonneg L x n)]
    unfold KernelData.atLevel
    have Hpow:time n^(x-L)≤1:=Real.rpow_le_one_of_one_le_of_nonpos (one_le_time n) (sub_nonpos.mpr hx.2)
    calc K.k x n*time n^(x-L)≤K.k x n*1:=mul_le_mul_of_nonneg_left Hpow (K.nonneg x n)
      _≤C:=by simpa using hbound x hx n
  have Hlim:∀ᵐ x ∂μ,Tendsto (fun n=>K.atLevel L x n) atTop (𝓝 (g x)):=by
    filter_upwards [h] with x hx
    change Tendsto (K.atLevel L x) atTop (𝓝 (g x))
    have Hg:g x=(if x=L then K.D L else 0):=by
      by_cases h:x=L
      · rw [if_pos h]; exact indicator_of_mem (by simpa using h) _
      · rw [if_neg h]; exact indicator_of_notMem (by simpa using h) _
    rw [Hg]; exact K.level_limit hx.1 hx.2
  have H:=tendsto_integral_of_dominated_convergence (fun _=>C)
    (fun n=>(K.level_measurable L n).aestronglyMeasurable)
    (integrable_const C) Hbound Hlim
  have Hg:∫ x,g x ∂μ=μ.real {L}*K.D L:=by
    unfold g; rw [integral_indicator_const _ (measurableSet_singleton L),smul_eq_mul]
  rw [Hg] at H
  exact H

end StudentMix
