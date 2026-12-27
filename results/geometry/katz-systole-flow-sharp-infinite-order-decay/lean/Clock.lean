module

public import Lift
public import Mathlib.Analysis.Calculus.Deriv.Inverse

@[expose] public section

/-! Regularized arclength parametrization. Adding ε before taking the primitive
retains a C¹ inverse even if the original curve has stationary points. -/
noncomputable section
open Filter Set Real intervalIntegral
namespace Katz

structure Clock where
  f : ℝ ≃o ℝ
  d : ℝ → ℝ
  zero : f 0 = 0
  one : f 1 = 1
  diff : ∀ s, HasDerivAt f (d s) s
  dc : Continuous d

lemma Clock.maps (r : Clock) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : r.f s ∈ Icc (0 : ℝ) 1 :=
  ⟨r.zero.symm.le.trans (r.f.monotone hs.1), (r.f.monotone hs.2).trans r.one.le⟩

def Lift.change {m d : ℕ} {G : Model m d} (c : Lift G) (r : Clock) : Lift G where
  k := c.k
  nz := c.nz
  z j := c.z j ∘ r.f
  w j := c.w j ∘ r.f
  τ := c.τ ∘ r.f
  dz j s := r.d s • c.dz j (r.f s)
  dw j s := r.d s * c.dw j (r.f s)
  v s := r.d s * c.v (r.f s)
  zder j s := (c.zder j (r.f s)).scomp s (r.diff s)
  wder j s := (c.wder j (r.f s)).scomp s (r.diff s)
  τder s := (c.τder (r.f s)).scomp s (r.diff s)
  dzc j := r.dc.smul ((c.dzc j).comp r.f.continuous)
  dwc j := r.dc.mul ((c.dwc j).comp r.f.continuous)
  vc := r.dc.mul (c.vc.comp r.f.continuous)
  sphere s hs := c.sphere _ (r.maps hs)
  twist := by intro j; simp only [Function.comp_apply, r.one, r.zero, c.twist]
  fixed := by intro j; simp only [Function.comp_apply, r.one, r.zero, c.fixed]
  winding := by simp only [Function.comp_apply, r.one, r.zero, c.winding]

private theorem primitive_surjective {v : ℝ → ℝ} (hv : Continuous v) {ε : ℝ}
    (he : 0 < ε) (h : ∀ s, ε ≤ v s) :
    Function.Surjective (fun t ↦ ∫ x in (0 : ℝ)..t, v x) := by
  have hi (s t : ℝ) (hst : s ≤ t) : (t-s)*ε ≤ ∫ x in s..t, v x := by
    simpa only [integral_const, smul_eq_mul] using integral_mono_on (μ := MeasureTheory.volume)
      hst (intervalIntegrable_const (c := ε)) (hv.intervalIntegrable _ _) (fun x _ ↦ h x)
  have hc : Continuous (fun t ↦ ∫ x in (0 : ℝ)..t, v x) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (integral_hasDerivAt_right (hv.intervalIntegrable _ _) (hv.stronglyMeasurableAtFilter _ _)
        hv.continuousAt).continuousAt
  intro y
  let a := |y| / ε
  have ha : 0 ≤ a := by unfold a; positivity
  have heq : a * ε = |y| := div_mul_cancel₀ _ he.ne'
  refine intermediate_value_univ (-a) a hc ?_
  constructor
  · rw [integral_symm]
    linarith only [hi (-a) 0 (by linarith), heq, neg_le_abs y]
  · linarith only [hi 0 a ha, heq, le_abs_self y]

theorem regular_clock {v : ℝ → ℝ} (hv : Continuous v) (hn : ∀ s, 0 ≤ v s)
    {ε : ℝ} (he : 0 < ε) :
    ∃ r : Clock, ∀ s, r.d s = ((∫ x in (0 : ℝ)..1, v x) + ε)/(v (r.f s) + ε) := by
  let L := (∫ x in (0 : ℝ)..1, v x) + ε
  have hl : 0 < L := add_pos_of_nonneg_of_pos (integral_nonneg zero_le_one (fun x _ ↦ hn x)) he
  let u := fun x ↦ (v x + ε)/L
  have hu : Continuous u := (hv.add continuous_const).div_const _
  have he' := div_pos he hl
  have hb (x) : ε/L ≤ u x := div_le_div_of_nonneg_right (le_add_of_nonneg_left (hn x)) hl.le
  let F := fun t ↦ ∫ x in (0 : ℝ)..t, u x
  have hd (t) : HasDerivAt F (u t) t :=
    integral_hasDerivAt_right (hu.intervalIntegrable _ _) (hu.stronglyMeasurableAtFilter _ _)
      hu.continuousAt
  have hm : StrictMono F := strictMono_of_deriv_pos fun t ↦ by
    rw [(hd t).deriv]; exact he'.trans_le (hb t)
  let f : ℝ ≃o ℝ := hm.orderIsoOfSurjective F (primitive_surjective hu he' hb)
  have hz : f 0 = 0 := by change F 0 = 0; simp [F]
  have ho : f 1 = 1 := by
    change F 1 = 1
    unfold F u
    rw [integral_div, integral_add (hv.intervalIntegrable _ _) intervalIntegrable_const,
      integral_const, sub_zero, one_smul]
    exact div_self hl.ne'
  have hp (t) := (he'.trans_le (hb t)).ne'
  refine ⟨⟨f.symm, fun x ↦ (u (f.symm x))⁻¹,
    f.symm_apply_eq.mpr hz.symm, f.symm_apply_eq.mpr ho.symm, ?_,
    (hu.comp f.symm.continuous).inv₀ (fun _ ↦ hp _)⟩, ?_⟩
  · intro s
    exact HasDerivAt.of_local_left_inverse f.symm.continuous.continuousAt
      (hd (f.symm s)) (hp _) (Eventually.of_forall (fun y ↦ f.apply_symm_apply y))
  · intro s
    exact inv_div _ _

end Katz
