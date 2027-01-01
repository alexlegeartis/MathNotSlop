import Similarity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

open Filter Set Finset Real MeasureTheory
open scoped Topology
namespace Density

noncomputable section

def lapExponent (θ c x : ℝ) : ℝ :=
  if θ=0 then log (1+c*x) else ((1+c*x)^θ-1)/θ

/-- Established tempered-stable and gamma Laplace transforms.
    The input is only the one-dimensional probability law, with arbitrary positive scales.
    See SSV (2010), Thm 5.2; Meerschaert-Nane-Vellaisamy (2013), (3.1)
    for 0<theta<1; gamma transform for theta=0. -/
def LaplacePrior : Prop :=
  ∀ θ c b : ℝ, 0≤θ → θ<1 → 0<c → 0<b →
    ∃ μ : Measure ℝ, μ univ=1 ∧ (∀ᵐ p ∂μ, 0≤p) ∧
      ∀ x≥0, Integrable (fun p => exp (-p*x)) μ ∧
        (∫ p, exp (-p*x) ∂μ)=exp (-b*lapExponent θ c x)

theorem model_composition {q r : ℝ} (hq : 0≤q) (hqr : q<r) (n : ℕ) :
    lapExponent (q/r) r ((model r (hq.trans hqr.le)).H n) =
      r*(model q hq).H n := by
  have hr : 0<r := hq.trans_lt hqr
  have hx : 0<((n:ℝ)+1) := by positivity
  have hbase : 1+r*(model r hr.le).H n = ((n:ℝ)+1)^r := by
    rw [model_H_pos hr.le hr]
    field_simp [hr.ne']
    <;> ring
  change lapExponent (q/r) r ((model r hr.le).H n) = _
  unfold lapExponent
  rw [hbase]
  rcases hq.eq_or_lt with hz|hp
  · subst q
    simp [model,logClock,Real.log_rpow hx]
  · have hθ : q/r ≠ 0 := (div_pos hp hr).ne'
    have hh : r*(q/r)=q := by field_simp
    rw [if_neg hθ, ← Real.rpow_mul hx.le, hh, model_H_pos hq hp]
    field_simp [hp.ne',hr.ne']
    <;> ring

def prefixQ (C : Clock) (a : ℕ→ℝ) (p : ℝ) (N : ℕ) :=
  ∑ n∈range N,mass C p n*a n

theorem prefix_zero (C : Clock) (a : ℕ→ℝ) (N : ℕ) : prefixQ C a 0 N=0 := by
  simp [prefixQ,mass,survival]

theorem prefix_le_one (C : Clock) (a : ℕ→ℝ) (ha : UnitSeq a) {p : ℝ} (hp : 0≤p)
    (N : ℕ) : prefixQ C a p N≤1 := by
  rcases hp.eq_or_lt with h|h
  · rw [← h,prefix_zero]; norm_num
  · exact (Q_prefix_le C a ha p h N).trans
      ((Q_bounds C a ha p h).2.trans (survival_le_one C p h.le 0))

/-- Finite-prefix scalar majorant (IV support, adapted). -/
theorem prefix_majorant (C : Clock) (a : ℕ→ℝ) (ha : UnitSeq a)
    {d δ p : ℝ} (hd : 0≤d) (hδ : 0<δ) (hp : 0≤p)
    (hs : ∀ p, 0<p → p<δ → Q C a p≤d) (N : ℕ) :
    prefixQ C a p N≤d+(1-exp (-p))/(1-exp (-δ)) := by
  have hden : 0<1-exp (-δ) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  rcases lt_or_ge p δ with hl|hl
  · have hx : prefixQ C a p N≤d := by
      rcases hp.eq_or_lt with he|he
      · rw [← he,prefix_zero]; exact hd
      · exact (Q_prefix_le C a ha p he N).trans (hs p he hl)
    exact hx.trans (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))) hden.le))
  · have hone : 1≤(1-exp (-p))/(1-exp (-δ)) := by
      apply (le_div_iff₀ hden).mpr
      rw [one_mul]
      exact sub_le_sub_left (exp_le_exp.mpr (neg_le_neg hl)) 1
    exact (prefix_le_one C a ha hp N).trans (by linarith)

theorem mixture_prefix (q r t : ℝ) (hq : 0≤q) (hqr : q<r) (ht : 0<t)
    (law : LaplacePrior) (a : ℕ→ℝ) (ha : UnitSeq a)
    {d δ : ℝ} (hd : 0≤d) (hδ : 0<δ)
    (hs : ∀ p, 0<p → p<δ → Q (model r (hq.trans hqr.le)) a p≤d) (N : ℕ) :
    prefixQ (model q hq) a t N ≤
      d+(1-exp (-(t/r)*lapExponent (q/r) r 1))/(1-exp (-δ)) := by
  have hr : 0<r := hq.trans_lt hqr
  obtain ⟨μ,hμ,hpos,hLap⟩ := law (q/r) r (t/r)
    (div_nonneg hq hr.le) ((div_lt_one hr).mpr hqr) hr (div_pos ht hr)
  letI : IsProbabilityMeasure μ := ⟨hμ⟩
  let C := model q hq
  let D := model r hr.le
  have hInt : ∀ n : ℕ, Integrable (fun p => mass D p n*a n) μ := fun n =>
    (((hLap _ (D.nonneg n)).1).sub ((hLap _ (D.nonneg (n+1))).1)).mul_const _
  have hSurv : ∀ n, (∫ p, survival D p n ∂μ)=survival C t n := by
    intro n
    unfold survival
    rw [(hLap _ (D.nonneg n)).2]
    congr 1
    change -(t/r)*lapExponent (q/r) r ((model r hr.le).H n) = -t*(model q hq).H n
    rw [model_composition hq hqr n]
    field_simp [hr.ne']
  have hpre : (∫ p, prefixQ D a p N ∂μ)=prefixQ C a t N := by
    unfold prefixQ
    rw [integral_finsetSum _ (fun n _ => hInt n)]
    apply sum_congr rfl
    intro n _
    rw [integral_mul_const]
    change (∫ p, survival D p n - survival D p (n+1) ∂μ)*a n = _
    rw [integral_sub (f:=fun p => survival D p n) (g:=fun p => survival D p (n+1)) ((hLap _ (D.nonneg n)).1) ((hLap _ (D.nonneg (n+1))).1)]
    rw [hSurv n,hSurv (n+1),mass]
  have hIntP : Integrable (fun p => prefixQ D a p N) μ :=
    integrable_finsetSum _ (fun n _ => hInt n)
  have he : Integrable (fun p : ℝ => exp (-p)) μ := by
    simpa using (hLap 1 zero_le_one).1
  let R : ℝ→ℝ := fun p => d+(1-exp (-p))/(1-exp (-δ))
  have hR : Integrable R μ :=
    (integrable_const d).add (((integrable_const (1:ℝ)).sub he).div_const _)
  have hle : (∫ p, prefixQ D a p N ∂μ) ≤ ∫ p, R p ∂μ :=
    integral_mono_ae hIntP hR (hpos.mono fun p hp => prefix_majorant D a ha hd hδ hp hs N)
  have hRe : (∫ p, R p ∂μ)=d+(1-exp (-(t/r)*lapExponent (q/r) r 1))/(1-exp (-δ)) := by
    unfold R
    have hI : Integrable (fun p : ℝ => (1-exp (-p))/(1-exp (-δ))) μ :=
      ((integrable_const (1:ℝ)).sub he).div_const _
    rw [integral_add (f:=fun _ : ℝ => d) (g:=fun p : ℝ => (1-exp (-p))/(1-exp (-δ))) (integrable_const d) hI,
      integral_div,integral_sub (f:=fun _ : ℝ => (1:ℝ)) (g:=fun p : ℝ => exp (-p)) (integrable_const (1:ℝ)) he]
    have hOne : (∫ p, exp (-p) ∂μ)=exp (-(t/r)*lapExponent (q/r) r 1) := by
      simpa using (hLap 1 zero_le_one).2
    rw [hOne]
    simp [integral_const, Measure.real, hμ]
  rw [hpre,hRe] at hle
  exact hle

theorem model_upper (law : LaplacePrior) (q r : ℝ) (hq : 0≤q) (hqr : q<r)
    (a : ℕ→ℝ) (ha : UnitSeq a) {d : ℝ}
    (hu : Upper posZero (Q (model r (hq.trans hqr.le)) a) d) :
    Upper posZero (Q (model q hq) a) d := by
  have hd : 0≤d := by
    by_contra! h
    obtain ⟨t,ht,ht'⟩ := (pos_eventually.and (hu (-d/2) (by linarith))).exists
    linarith [(Q_bounds (model r (hq.trans hqr.le)) a ha t ht).1]
  intro ε hε
  obtain ⟨δ,hδ,hs⟩ := eventually_pos_radius (hu (ε/2) (by positivity))
  let θ := q/r
  let f : ℝ→ℝ := fun t => (1-exp (-(t/r)*lapExponent θ r 1))/(1-exp (-δ))
  have hfcont : Continuous f := by unfold f; fun_prop
  have hlim : Tendsto f posZero (𝓝 0) := by
    have hh : Tendsto f (𝓝 0) (𝓝 (f 0)) := hfcont.continuousAt
    have hz : f 0=0 := by simp [f]
    rw [hz] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  filter_upwards [pos_eventually,hlim.eventually (Iio_mem_nhds (show (0:ℝ)<ε/2 by positivity))] with t ht ht'
  have hP : ∀ N, prefixQ (model q hq) a t N≤d+ε := by
    intro N
    have hh := mixture_prefix q r t hq hqr ht law a ha
      (show 0≤d+ε/2 by positivity) hδ hs N
    change f t < ε/2 at ht'
    unfold f θ at ht'
    linarith
  have hs' := (hasSum_iff_tendsto_nat_of_nonneg
    (fun n => mul_nonneg (mass_nonneg (model q hq) t ht.le n) (ha n).1) _).mp
    (weighted_mass_summable (model q hq) a ha t ht).hasSum
  exact le_of_tendsto hs' (Eventually.of_forall hP)

theorem Q_compl_sum (C : Clock) (a : ℕ→ℝ) (ha : UnitSeq a) :
    Tendsto (fun t => Q C a t+Q C (compl a) t) posZero (𝓝 1) :=
  (Q_one_tendsto C).congr' (pos_eventually.mono fun t ht => (Q_compl C a ha t ht).symm)

theorem model_lower (law : LaplacePrior) (q r : ℝ) (hq : 0≤q) (hqr : q<r)
    (a : ℕ→ℝ) (ha : UnitSeq a) {d : ℝ}
    (hl : Lower posZero (Q (model r (hq.trans hqr.le)) a) d) :
    Lower posZero (Q (model q hq) a) d := by
  have hu := lower_to_upper_compl (Q_compl_sum _ a ha) d hl
  have h := model_upper law q r hq hqr (compl a) (compl_unit a ha) hu
  exact upper_compl_to_lower (Q_compl_sum _ a ha) d h

/-- Full all-parameter analytic endpoint nesting (Open Problem 1(b)). -/
theorem analytic_nesting (law : LaplacePrior) (α β : ℝ) (hα : -1≤α) (hαβ : α≤β)
    (a : ℕ→ℝ) (ha : UnitSeq a) :
    let A := actualClock α hα
    let B := actualClock β (hα.trans hαβ)
    liminf (Delta B a) posZero ≤ liminf (Delta A a) posZero ∧
    liminf (Delta A a) posZero ≤ limsup (Delta A a) posZero ∧
    limsup (Delta A a) posZero ≤ limsup (Delta B a) posZero := by
  dsimp only
  let A := actualClock α hα
  let B := actualClock β (hα.trans hαβ)
  have hb (C : Clock) := pos_eventually.mono fun t ht => Delta_bounds C a ha t ht
  have hmid : liminf (Delta A a) posZero ≤ limsup (Delta A a) posZero :=
    liminf_le_limsup ⟨1,(hb A).mono fun _ h => h.2⟩ ⟨0,(hb A).mono fun _ h => h.1⟩
  rcases hαβ.eq_or_lt with h|h
  · subst β; exact ⟨le_rfl,hmid,le_rfl⟩
  · let q := α+1
    let r := β+1
    have hq : 0≤q := by dsimp [q]; linarith
    have hqr : q<r := by dsimp [q,r]; linarith
    let D := model q hq
    let E := model r (hq.trans hqr.le)
    have hA := near_smallUpper A D a ha (actual_near_and_fine α hα).1
    have hB := near_smallUpper B E a ha (actual_near_and_fine β (hα.trans h.le)).1
    have hU := hA.1.transfer (model_upper law q r hq hqr a ha (hB.2.transfer (upper_Delta ha)))
    have hL := hA.2.reverseLower (model_lower law q r hq hqr a ha (hB.1.reverseLower (lower_Delta ha)))
    exact ⟨(lower_iff (hb A)).mp hL,hmid,(upper_iff (hb A)).mp hU⟩

end
end Density
