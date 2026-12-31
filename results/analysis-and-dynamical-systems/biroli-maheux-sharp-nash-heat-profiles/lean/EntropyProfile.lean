import Window
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace BM
def weight (x : ℝ) : ℝ := Real.exp (-U x)
def entropy (f : ℝ → ℝ) (x : ℝ) : ℝ := (f x)^2 * Real.log ((f x)^2)
structure WeightedUnit where
  f : ℝ → ℝ
  d : ℝ → ℝ
  local_int : ∀ a b, IntervalIntegrable d volume a b
  local_AC : ∀ a b, f b-f a=∫ x in a..b, d x
  norm_int : Integrable (fun x => weight x*(f x)^2) volume
  energy_int : Integrable (fun x => weight x*(d x)^2) volume
  norm_one : (∫ x, weight x*(f x)^2)=1

def score (t : ℝ) (f : WeightedUnit) : ℝ :=
  (∫ x, weight x*entropy f.f x)-t*(∫ x, weight x*(f.d x)^2)
def H0 (t : ℝ) : ℝ := sSup (Set.range (score t))

structure CompactUnit where
  h : ℝ → ℝ
  smooth : ContDiff ℝ ⊤ h
  supp : ∀ x, 1 < |x| → h x=0
  l2i : Integrable (fun x => (h x)^2) volume
  ent_i : Integrable (entropy h) volume
  der_i : Integrable (fun x => (deriv h x)^2) volume
  norm_one : (∫ x, (h x)^2)=1

def ent0 (h : CompactUnit) : ℝ := ∫ x, entropy h.h x
def kin0 (h : CompactUnit) : ℝ := ∫ x, (deriv h.h x)^2
def translated (h : CompactUnit) (c x : ℝ) : ℝ := Real.exp (U x/2)*h.h (x-c)

-- Explicit established background: the source's Eq (4.5) on its entire form
-- domain, and the smooth compactly supported ground-state transformation.
-- The latter is the standard integration-by-parts identity before the
-- Euclidean log-Sobolev inequality (source Step 1, p204).
structure GroundStateFacts where
  ent_integrable : ∀ f : WeightedUnit, Integrable (fun x => weight x*entropy f.f x) volume
  upper : ∀ t : ℝ, 0<t → BddAbove (Set.range (potential t)) →
    ∀ f : WeightedUnit, score t f ≤ sSup (Set.range (potential t)) -
      (1/2:ℝ)*Real.log (Real.pi*Real.exp 2*t)
  bump : CompactUnit
  translation : ∀ h : CompactUnit, ∀ c : ℝ, ∃ f : WeightedUnit,
    f.f=translated h c ∧ f.d=deriv (translated h c) ∧
    ∀ t : ℝ, Integrable (fun z => potential t (c+z)*(h.h z)^2) volume ∧
      score t f=ent0 h-t*kin0 h+∫ z, potential t (c+z)*(h.h z)^2

theorem H_upper (K : GroundStateFacts) (t : ℝ) (ht : 0<t) (ht' : t≤1/8) :
    H0 t≤ (1-4*t)*scale t+12/t-(1/2:ℝ)*Real.log (Real.pi*Real.exp 2*t) := by
  let B := (1-4*t)*scale t+12/t
  have hb : ∀ x, potential t x≤B := by
    intro x; rw [potential_eq]; exact P_upper t ht ht' _ (Y_nonneg x)
  have hbb : BddAbove (Set.range (potential t)) := ⟨B, by rintro _ ⟨x,rfl⟩; exact hb x⟩
  have hs : sSup (Set.range (potential t))≤B := csSup_le (Set.range_nonempty _) (by rintro _ ⟨x,rfl⟩; exact hb x)
  have hscore : ∀ f, score t f ≤ B-(1/2:ℝ)*Real.log (Real.pi*Real.exp 2*t) := by
    intro f; linarith [K.upper t ht hbb f]
  obtain ⟨f,_,_,_⟩ := K.translation K.bump 0
  unfold H0
  exact csSup_le ⟨score t f,⟨f,rfl⟩⟩ (by rintro _ ⟨g,rfl⟩; exact hscore g)

theorem H_bdd (K : GroundStateFacts) (t : ℝ) (ht : 0<t) (ht' : t≤1/8) :
    BddAbove (Set.range (score t)) := by
  let B := (1-4*t)*scale t+12/t
  have hb : ∀ x, potential t x≤B := by
    intro x; rw [potential_eq]; exact P_upper t ht ht' _ (Y_nonneg x)
  have hbb : BddAbove (Set.range (potential t)) := ⟨B, by rintro _ ⟨x,rfl⟩; exact hb x⟩
  exact ⟨sSup (Set.range (potential t))-(1/2:ℝ)*Real.log (Real.pi*Real.exp 2*t),
    by rintro _ ⟨f,rfl⟩; exact K.upper t ht hbb f⟩

theorem H_lower (K : GroundStateFacts) (d : ℝ) (hd : 0<d) (hd' : d≤1/8) :
    ∀ᶠ s in atTop, ent0 K.bump-(1/s)*kin0 K.bump+(1-8*d)*scale (1/s)≤H0 (1/s) := by
  filter_upwards [window_lower d hd hd', eventually_ge_atTop (8:ℝ)] with s hwin hs
  have ht : 0<1/s := by positivity
  have ht' : 1/s≤1/8 := by apply (div_le_div_iff₀ (by positivity : 0<s) (by norm_num : (0:ℝ)<8)).2; linarith
  obtain ⟨f,_,_,hf⟩ := K.translation K.bump (center s)
  obtain ⟨hi,he⟩ := hf (1/s)
  let L := (1-8*d)*scale (1/s)
  have hp : ∀ z, L*(K.bump.h z)^2≤potential (1/s) (center s+z)*(K.bump.h z)^2 := by
    intro z
    by_cases hz : |z|≤1
    · exact mul_le_mul_of_nonneg_right (hwin z hz) (sq_nonneg _)
    · rw [K.bump.supp z (lt_of_not_ge hz)]; simp
  have hm := integral_mono (K.bump.l2i.const_mul L) hi hp
  rw [integral_const_mul,K.bump.norm_one,mul_one] at hm
  have hbound : score (1/s) f≤H0 (1/s) := le_csSup (H_bdd K (1/s) ht ht') ⟨f,rfl⟩
  linarith [he,hm,hbound]

theorem scale_inv {s : ℝ} (hs : s≠0) : scale (1/s)=Real.exp (s-3) := by unfold scale z0; field_simp
theorem err_poly_zero : Tendsto (fun s : ℝ => s/Real.exp (s-3)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (Real.exp 3)
  simp only [pow_one,mul_zero] at h
  convert h using 1
  funext s
  rw [div_eq_mul_inv,←Real.exp_neg, show -(s-3)=3 + -s by ring,Real.exp_add]
  ring

theorem err_const_zero (c : ℝ) :
    Tendsto (fun s : ℝ => c/Real.exp (s-3)) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (c*Real.exp 3)
  simp only [mul_zero] at h
  convert h using 1
  funext s
  rw [div_eq_mul_inv,←Real.exp_neg, show -(s-3)=3 + -s by ring,Real.exp_add]
  ring

theorem err_log_zero (C : ℝ) (hC : 0<C) :
    Tendsto (fun s : ℝ => Real.log (C*(1/s))/Real.exp (s-3)) atTop (𝓝 0) := by
  have he := (err_const_zero (Real.log C)).sub err_poly_zero
  have h0 := err_const_zero (Real.log C)
  simp only [sub_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' he h0
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
    have hpos : 0<s := by linarith
    have hd := Real.log_nonneg hs
    have hlog := Real.log_le_self (le_of_lt hpos)
    rw [Real.log_mul hC.ne' (by positivity : (1/s:ℝ)≠0),one_div,Real.log_inv]
    rw [←sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (Real.exp_nonneg _)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
    have hpos : 0<s := by linarith
    have hd := Real.log_nonneg hs
    rw [Real.log_mul hC.ne' (by positivity : (1/s:ℝ)≠0),one_div,Real.log_inv]
    exact div_le_div_of_nonneg_right (by linarith) (Real.exp_nonneg _)

theorem H0_asymptotic (K : GroundStateFacts) :
    Tendsto (fun s : ℝ => H0 (1/s)/Real.exp (s-3)) atTop (𝓝 1) := by
  have hInv : Tendsto (fun s : ℝ => 1/s) atTop (𝓝 0) := by simpa [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0))
  have hlog := err_log_zero (Real.pi*Real.exp 2) (by positivity)
  have hup := ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1)).sub (hInv.const_mul 4)).add (err_poly_zero.const_mul 12) |>.sub (hlog.const_mul (1/2))
  simp only [mul_zero,sub_zero,add_zero] at hup
  rw [tendsto_order]
  constructor
  · intro l hl
    let d := min (1/8) ((1-l)/16)
    have hd : 0<d := by dsimp [d]; exact lt_min (by norm_num) (by linarith)
    have hd' : d≤1/8 := min_le_left _ _
    have hgap : l<1-8*d := by
      have hh : d≤(1-l)/16 := min_le_right _ _
      linarith
    have herr := (err_const_zero (ent0 K.bump)).sub (hInv.mul (err_const_zero (kin0 K.bump)))
    simp only [mul_zero,sub_zero] at herr
    have htend := (tendsto_const_nhds : Tendsto (fun _ : ℝ => 1-8*d) atTop (𝓝 (1-8*d))).add herr
    simp only [add_zero] at htend
    filter_upwards [(tendsto_order.mp htend).1 l hgap, H_lower K d hd hd', eventually_gt_atTop (0:ℝ)] with s hs hlo hpos
    rw [scale_inv hpos.ne'] at hlo
    apply lt_of_lt_of_le hs
    have hdiv := div_le_div_of_nonneg_right hlo (Real.exp_nonneg (s-3))
    convert hdiv using 1
    field_simp [Real.exp_ne_zero] <;> ring
  · intro u hu
    filter_upwards [(tendsto_order.mp hup).2 u hu,eventually_ge_atTop (8:ℝ)] with s hs h8
    have hpos : 0<s := by linarith
    have ht : 0<1/s := by positivity
    have ht' : 1/s≤1/8 := by apply (div_le_div_iff₀ hpos (by norm_num : (0:ℝ)<8)).2; linarith
    have h := H_upper K (1/s) ht ht'
    rw [scale_inv hpos.ne'] at h
    apply lt_of_le_of_lt _ hs
    have hdiv := div_le_div_of_nonneg_right h (Real.exp_nonneg (s-3))
    convert hdiv using 1
    field_simp [Real.exp_ne_zero] <;> ring
end BM

