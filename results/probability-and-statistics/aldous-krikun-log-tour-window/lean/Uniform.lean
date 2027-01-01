import Scale
import Window
import CeilFit
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
open Set Filter Topology MeasureTheory
namespace AK
noncomputable section
variable {d : ℕ} [MeasurableSpace (Config d)]
variable (μ : Measure (Config d)) [IsProbabilityMeasure μ]
variable (U : ℕ→ℝ→Measure (Config d))
def rootSide (d : ℕ) (V : ℝ) : ℝ := V^(1/(d:ℝ))
lemma rootSide_pow (hd : 1≤d) {V : ℝ} (hV : 0≤V) : (rootSide d V)^d=V := by
  unfold rootSide
  rw [←Real.rpow_natCast,←Real.rpow_mul hV]
  rw [one_div,mul_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega : d≠0)),Real.rpow_one]
/-- U r s is the law of the set of r independent uniform points in Cube d s;
    dilation of the whole configuration gives the uniform law in the dilated cube. -/
structure UniformBasic : Prop where
  prob : ∀ r s, IsProbabilityMeasure (U r s)
  scale : ∀ (r : ℕ) (s k : ℝ), 0<k → ∀ E : Set (Config d), MeasurableSet E →
    (U r (k*s)).real E=(U r s).real ((scaleC k) ⁻¹' E)
/-- Aldous–Krikun Theorem 2.1(a,b), for the unit-density iid sample and
    a fixed visited fraction. The probability-cut statement is its L² consequence. -/
structure AKFraction (c : ℝ) (cf : ℝ→ℝ) : Prop where
  cont0 : Tendsto cf (𝓝[>] (0:ℝ)) (𝓝 c)
  high : ∀ δ∈Ioo 0 1, ∀ b>cf δ,
    Tendsto (fun r : ℕ => (U r (rootSide d r)).real
      (CEvent d (rootSide d r) ⌈δ*(r:ℝ)⌉₊ (b*⌈δ*(r:ℝ)⌉₊))) atTop (𝓝 1)
/-- Conditional iid selection from the Poisson process on an extension.
    The first marginal is the original configuration; on good, the second is an
    r-point subset of the first in the specified cube, with conditional law U r s.
    The bound on good is the ordinary Poisson count Chebyshev bound. -/
structure SelectionWitness (r : ℕ) (s : ℝ) where
  joint : Measure (Config d × Config d)
  prob : IsProbabilityMeasure joint
  good : Set (Config d × Config d)
  good_meas : MeasurableSet good
  contained : ∀ z∈good,z.2⊆z.1∩Cube d s
  first : ∀ E : Set (Config d), MeasurableSet E → joint.real (Prod.fst ⁻¹' E)=μ.real E
  conditional : ∀ E : Set (Config d), MeasurableSet E →
    joint.real (good∩Prod.snd ⁻¹' E)=joint.real good*(U r s).real E
  good_bound : 1-s^d/(s^d-r)^2≤joint.real good
def SelectionData : Prop := ∀ (r : ℕ) (s : ℝ), 0<s → (r:ℝ)<s^d → Nonempty (SelectionWitness μ U r s)
lemma selection_lower (hPPP : PPPBasic μ) (hU : UniformBasic U) (hS : SelectionData μ U)
    {r k m : ℕ} {s S b a : ℝ} (hs : 0<s) (hr : (r:ℝ)<s^d) (hfit : s≤S)
    (hm : m≤k) (hb : b*(k:ℝ)≤a*m) :
    (1-s^d/(s^d-r)^2)*(U r s).real (CEvent d s k (b*k))≤tourP μ S m a := by
  obtain ⟨sel⟩ := hS r s hs hr
  letI : IsProbabilityMeasure sel.joint := sel.prob
  letI : IsProbabilityMeasure (U r s) := hU.prob r s
  have he : sel.good∩Prod.snd ⁻¹' CEvent d s k (b*k) ⊆ Prod.fst ⁻¹' CEvent d S m (a*m) := by
    rintro z ⟨hg,hz⟩
    have hsub : z.2∩Cube d s⊆z.1∩Cube d S := by
      intro x hx
      have hx' := sel.contained z hg hx.1
      refine ⟨hx'.1,?_⟩
      intro i
      exact ⟨(hx.2 i).1,((hx.2 i).2).trans hfit⟩
    exact cycle_mono (cycle_shortcut hz hm) hsub hb
  calc
    _ ≤ sel.joint.real sel.good*(U r s).real (CEvent d s k (b*k)) :=
      mul_le_mul_of_nonneg_right sel.good_bound measureReal_nonneg
    _ = _ := (sel.conditional _ (hPPP.cycle_meas s k (b*k))).symm
    _ ≤ sel.joint.real (Prod.fst ⁻¹' CEvent d S m (a*m)) := measureReal_mono he
    _ = _ := sel.first _ (hPPP.cycle_meas S m (a*m))
lemma uniform_fraction_scaled (hPPP : PPPBasic μ) (hU : UniformBasic U) {c : ℝ} {cf : ℝ→ℝ}
    (hF : AKFraction U c cf) {δ η b : ℝ} (hδ : δ∈Ioo 0 1) (hη : 0<η)
    (hb : (1+η)^(1/(d:ℝ))*cf δ<b) :
    Tendsto (fun r : ℕ => (U r (rootSide d ((1+η)*r))).real
      (CEvent d (rootSide d ((1+η)*r)) ⌈δ*(r:ℝ)⌉₊ (b*⌈δ*(r:ℝ)⌉₊))) atTop (𝓝 1) := by
  let k := (1+η)^(1/(d:ℝ))
  have hk : 0<k := Real.rpow_pos_of_pos (by linarith) _
  have hb' : cf δ<b/k := (lt_div_iff₀ hk).2 (by simpa [k,mul_comm] using hb)
  have H := hF.high δ hδ (b/k) hb'
  apply H.congr
  intro r
  have he : rootSide d ((1+η)*(r:ℝ))=k*rootSide d r := Real.mul_rpow (by linarith) (Nat.cast_nonneg _)
  rw [he,hU.scale _ _ _ hk _ (hPPP.cycle_meas _ _ _)]
  have hE : scaleC k ⁻¹' CEvent d (k*rootSide d r) ⌈δ*(r:ℝ)⌉₊ (b*⌈δ*(r:ℝ)⌉₊) =
      CEvent d (rootSide d r) ⌈δ*(r:ℝ)⌉₊ ((b/k)*⌈δ*(r:ℝ)⌉₊) := by
    ext S
    change scaleC k S∈CEvent d (k*rootSide d r) _ _ ↔ S∈CEvent d (rootSide d r) _ _
    rw [show b*(⌈δ*(r:ℝ)⌉₊:ℝ)=k*((b/k)*⌈δ*(r:ℝ)⌉₊) by field_simp [hk.ne'] <;> ring]
    exact scale_CEvent hk _ _ _
  rw [hE]
/-- Superlogarithmic upper bound, using actual conditional sampling and shortcutting. -/
theorem superlog_high (hPPP : PPPBasic μ) (hU : UniformBasic U) (hS : SelectionData μ U)
    {c : ℝ} {cf : ℝ→ℝ} (hF : AKFraction U c cf) (hd : 1≤d)
    {side : ℕ→ℝ} {m : ℕ→ℕ} (hside : Tendsto side atTop atTop) (hm : Tendsto m atTop atTop)
    (hv : Tendsto (fun n => (m n:ℝ)/(side n)^d) atTop (𝓝 0)) {a : ℝ} (ha : c<a) :
    Tendsto (fun n => tourP μ (side n) (m n) a) atTop (𝓝 1) := by
  obtain ⟨δ,η,b,hδ,hδ1,hη,hb,hba⟩ := choose_fractions d hF.cont0 ha
  let r := fun n => countR δ (m n)
  let k := fun n => countK δ (m n)
  let s := fun n => rootSide d ((1+η)*(r n:ℝ))
  obtain ⟨hr,hk,hro,hfit⟩ := ceil_fit hδ hη hd hm (hside.eventually (eventually_gt_atTop 0)) hv
  have hUlim := (uniform_fraction_scaled μ U hPPP hU hF ⟨hδ,hδ1⟩ hη hb).comp hr
  have hk' : Tendsto (fun n => b*(k n:ℝ)/(m n:ℝ)) atTop (𝓝 b) := by
    simpa only [← mul_div_assoc,mul_one] using hk.const_mul b
  have hgood : Tendsto (fun n => 1-(1+η)/(η^2*(r n:ℝ))) atTop (𝓝 1) := by
    have H := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hr).const_mul_atTop (pow_pos hη 2)
    have H' := H.const_div_atTop (1+η)
    simpa using H'.const_sub 1
  have H := hgood.mul hUlim
  rw [one_mul] at H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' H tendsto_const_nhds _
    (Eventually.of_forall (fun n => tour_le_one μ _ _ _))
  filter_upwards [hr.eventually (eventually_gt_atTop 0),hm.eventually (eventually_gt_atTop 0),
    hfit,hk'.eventually_lt_const hba] with n hn hmpos hsn hkn
  have hs : 0<s n := Real.rpow_pos_of_pos (mul_pos (by linarith) (Nat.cast_pos.mpr hn)) _
  have hp : (s n)^d=(1+η)*(r n:ℝ) := rootSide_pow hd (by positivity)
  have hlt : (r n:ℝ)<(s n)^d := by rw [hp]; nlinarith [mul_pos hη (Nat.cast_pos.mpr hn)]
  have hc : b*(k n:ℝ)≤a*m n := ((div_lt_iff₀ (Nat.cast_pos.mpr hmpos)).mp hkn).le
  have hsel := selection_lower μ U hPPP hU hS hs hlt hsn (count_le hδ (m n)) hc
  rw [hp] at hsel
  have he : (1+η)*(r n:ℝ)/((1+η)*(r n:ℝ)-r n)^2 = (1+η)/(η^2*(r n:ℝ)) := by
    field_simp [hη.ne',Nat.cast_ne_zero.mpr hn.ne']
    <;> ring
  rw [he] at hsel
  exact hsel
end
end AK
