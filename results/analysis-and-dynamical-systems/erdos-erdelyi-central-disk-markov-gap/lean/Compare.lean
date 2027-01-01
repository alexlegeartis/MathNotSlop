import Local
import GreenGeom
import Strip
import Mathlib.Tactic.FieldSimp

noncomputable section
open Complex Real Polynomial Set Metric InnerProductSpace
namespace ErdosGap

/-- The classical maximum principle for log-modulus minus a harmonic function.
This generic version applies on each component of any open set. The last premise
is the boundary condition at infinity (equivalently apply on bounded truncations
and let the comparison error vanish). See Arcozzi, Subharmonic functions, Theorem 5(ii).
No particular domain, barrier or zero restriction is part of the input. -/
def LogCompareInput : Prop := ∀ (U:Set ℂ) (F:ℂ→ℂ) (v:ℂ→ℝ), IsOpen U →
    AnalyticOnNhd ℂ F U → ContinuousOn F (closure U) →
    HarmonicOnNhd v U → ContinuousOn v (closure U) →
    (∀ z∈closure U, z∉U → ‖F z‖≤Real.exp (v z)) →
    (∀ e>0, ∃ B:ℝ, ∀ z∈U, B≤‖z‖ → ‖F z‖≤Real.exp (v z+e)) →
    ∀ z∈U, ‖F z‖≤Real.exp (v z)

def A (r : ℝ) (n : ℕ) : ℝ := (n:ℝ)*eta r/(6*Real.log 5)

def barrier (r : ℝ) (n : ℕ) (z : ℂ) : ℝ := (n:ℝ)*z.im-A r n*G r z

lemma A_nonneg {r:ℝ} (hr:0<r) (n:ℕ) : 0≤A r n := by
  have hη:=eta_pos hr
  have hl : 0<Real.log 5 := Real.log_pos (by norm_num)
  unfold A; positivity

lemma A_log (r:ℝ) (n:ℕ) : A r n * Real.log 5 = (n:ℝ)*eta r/6 := by
  have hl : Real.log 5≠0 := (Real.log_pos (by norm_num)).ne'
  unfold A; field_simp <;> ring

lemma A_delta (r:ℝ) (n:ℕ) (y:ℝ) : A r n*(eta r*y/10)=(n:ℝ)*delta r*y := by
  have hl : Real.log 5≠0 := (Real.log_pos (by norm_num)).ne'
  unfold A delta; field_simp <;> ring

lemma barrier_harm {r:ℝ} (hr:0<r) (n:ℕ) : HarmonicOnNhd (barrier r n) (exterior r) := by
  intro z hz
  unfold barrier
  have h1 : HarmonicAt (fun z : ℂ => z.im) z := analyticAt_id.harmonicAt_im
  have ha := (G_harm hr z hz).const_smul (c := A r n)
  exact (h1.const_smul (c := (n:ℝ))).sub ha

lemma barrier_cont {r:ℝ} (hr:0<r) (n:ℕ) : ContinuousOn (barrier r n) (closure (exterior r)) := by
  unfold barrier
  exact (show ContinuousOn (fun z : ℂ => (n:ℝ)*z.im) (closure (exterior r)) by fun_prop).sub
    ((continuousOn_const.mul (G_cont hr)).mono (ext_closure r))

lemma barrier_boundary (growth : GrowthInput) (poisson : PoissonInput)
    {p : Polynomial ℝ} {n : ℕ} {M r : ℝ} (hn:0<n) (hM:0<M)
    (hr:0<r) (hr1:r<1) (hp:p.natDegree≤n) (hb:Bound p M) (ha:Avoids p r)
    {z:ℂ} (hz:z∈closure (exterior r)) (hnot:z∉exterior r) :
    ‖f p M z‖ ≤ Real.exp (barrier r n z) := by
  have hz' := ext_closure r hz
  rcases ext_boundary hz hnot with hi|hc
  · have hG := G_real hr hz' hi
    have H := f_growth growth hM hp hb z
    rw [hi,abs_zero,mul_zero,Real.exp_zero] at H
    simpa [barrier,hi,hG] using H
  · have H := local_deficit growth poisson hn hM hr hr1 hp hb ha hc.le
    apply H.trans (Real.exp_le_exp.mpr ?_)
    have hG := G_circle hr hz' hc
    have hh := mul_le_mul_of_nonneg_left hG (A_nonneg hr n)
    rw [A_log] at hh
    unfold barrier
    linarith

lemma barrier_infty (growth : GrowthInput)
    {p : Polynomial ℝ} {n : ℕ} {M r : ℝ} (hM:0<M)
    (hr:0<r) (hp:p.natDegree≤n) (hb:Bound p M) :
    ∀ e>0, ∃ B:ℝ, ∀ z∈exterior r, B≤‖z‖→ ‖f p M z‖≤Real.exp (barrier r n z+e) := by
  intro e he
  let B := ‖z0 r‖+2*A r n*eta r/e+1
  refine ⟨B,?_⟩
  intro z hz hzB
  have hz' : z∈exteriorClosed r := ⟨hz.1.le,hz.2.le⟩
  have h1 := (norm_pos_ext hr hz').1
  have Ge := G_decay hr hz'
  have hA := A_nonneg hr n
  have ht := norm_add_le (z-z0 r) (z0 r)
  rw [sub_add_cancel] at ht
  have H : 2*A r n*eta r/e ≤ ‖z-z0 r‖ := by dsimp [B] at hzB; linarith
  have H' := (div_le_iff₀ he).mp H
  have hmul := mul_le_mul_of_nonneg_left Ge hA
  have H₂ : A r n * (2*eta r/‖z-z0 r‖) ≤ e := by
    rw [← mul_div_assoc,div_le_iff₀ h1]
    linarith only [H']
  have hε := hmul.trans H₂
  have hg := f_growth growth hM hp hb z
  rw [abs_of_nonneg hz.1.le] at hg
  apply hg.trans (Real.exp_le_exp.mpr ?_)
  unfold barrier; linarith

lemma propagated (growth : GrowthInput) (poisson : PoissonInput) (compare : LogCompareInput)
    {p : Polynomial ℝ} {n : ℕ} {M r : ℝ} (hn:0<n) (hM:0<M)
    (hr:0<r) (hr1:r<1) (hp:p.natDegree≤n) (hb:Bound p M) (ha:Avoids p r)
    {z:ℂ} (hz:z∈exterior r) : ‖f p M z‖≤Real.exp (barrier r n z) := by
  apply compare (exterior r) (f p M) (barrier r n) (ext_open r) (fun z _ => f_analytic p M z)
  · exact (show Continuous (f p M) from continuous_iff_continuousAt.2 (fun z => (f_analytic p M z).continuousAt)).continuousOn
  · exact barrier_harm hr n
  · exact barrier_cont hr n
  · exact fun z hz hnz => barrier_boundary growth poisson hn hM hr hr1 hp hb ha hz hnz
  · exact barrier_infty growth hM hr hp hb
  · exact hz

lemma near_bound (growth : GrowthInput) (poisson : PoissonInput) (compare : LogCompareInput)
    {p : Polynomial ℝ} {n : ℕ} {M r : ℝ} (hn:0<n) (hM:0<M)
    (hr:0<r) (hr1:r<1) (hp:p.natDegree≤n) (hb:Bound p M) (ha:Avoids p r)
    {z:ℂ} (hx:-1≤z.re) (hx':z.re≤Real.pi+1) (hy:0≤z.im) (hy':z.im≤eta r/4) :
    ‖t p z‖ ≤ M*Real.exp ((1-delta r)*(n:ℝ)*z.im) := by
  have H : ‖f p M z‖ ≤ Real.exp ((1-delta r)*(n:ℝ)*z.im) := by
    rcases hy.eq_or_lt with h0|hy0
    · have h := f_growth growth hM hp hb z
      simpa [← h0] using h
    · have h := propagated growth poisson compare hn hM hr hr1 hp hb ha (near_exterior hr hy0 hy')
      have H := mul_le_mul_of_nonneg_left (G_near_lower hr hr1 hx hx' hy0 hy') (A_nonneg hr n)
      rw [A_delta] at H
      apply h.trans (Real.exp_le_exp.mpr ?_)
      unfold barrier
      linarith only [H]
  rw [f,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hM,div_le_iff₀ hM,mul_comm] at H
  exact H

lemma strip_bound (growth : GrowthInput) (poisson : PoissonInput) (compare : LogCompareInput)
    {p : Polynomial ℝ} {n : ℕ} {M r : ℝ} (hn:0<n) (hM:0<M)
    (hr:0<r) (hr1:r<1) (hp:p.natDegree≤n) (hb:Bound p M) (ha:Avoids p r) :
    ∀ z:ℂ, |z.im|≤eta r/4 → ‖t p z‖≤ M*Real.exp ((1-delta r)*(n:ℝ)*(eta r/4)) := by
  intro z hz
  obtain ⟨w,hw,hw',hiy,hnorm⟩ := strip_reduce p z
  have h := near_bound growth poisson compare hn hM hr hr1 hp hb ha
      (by linarith : -1≤w.re) (by linarith : w.re≤Real.pi+1) (by rw [hiy]; positivity) (hiy ▸ hz)
  rw [hnorm] at h
  have hδ := (delta_range hr hr1).2
  apply h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM.le)
  gcongr
  rwa [hiy]
end ErdosGap
