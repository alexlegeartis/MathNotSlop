import PoissonLimits
import Coupling
import Transfer
import Bridge
open Set Filter Topology MeasureTheory
namespace AK
noncomputable section
variable {d : ℕ} [MeasurableSpace (Config d)]
variable (μ : Measure (Config d)) [IsProbabilityMeasure μ]
variable (U : ℕ→ℝ→Measure (Config d))
def BinTourLimit (m : ℕ→ℕ) (a : ℝ) : Prop :=
  (∀ b<a,Tendsto (fun n => binP U n (m n) b) atTop (𝓝 0)) ∧
  (∀ b>a,Tendsto (fun n => binP U n (m n) b) atTop (𝓝 1))
def kD (d : ℕ) (u : ℝ) (n : ℕ) := rootSide d (intensity u n)
lemma kD_lim (d : ℕ) (u : ℝ) : Tendsto (kD d u) atTop (𝓝 1) := scale_lim u d
lemma kD_pow (hd : 1≤d) {u : ℝ} (hu : u=1 ∨ u= -1) {n : ℕ} (hn : 2≤n) :
    kD d u n ^ d=intensity u n := rootSide_pow hd (int_pos hu hn).le
lemma kD_err (hd : 1≤d) {u : ℝ} (hu : u=1 ∨ u= -1) :
    Tendsto (fun n => err d n (kD d u n)) atTop (𝓝 0) := by
  apply (err_lim hu).congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  unfold err
  rw [kD_pow hd hu hn]
lemma kD_sign (hd : 1≤d) {n : ℕ} (hn : 2≤n) :
    0<kD d (-1) n ∧ kD d (-1) n<1 ∧ 1<kD d 1 n := by
  have hδ : 0<(1/(d:ℝ)) := one_div_pos.mpr (by exact_mod_cast (show 0<d from hd))
  have he : 0<epsN n := inv_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))))
  refine ⟨Real.rpow_pos_of_pos (int_pos (Or.inr rfl) hn) _,Real.rpow_lt_one (int_pos (Or.inr rfl) hn).le ?_ hδ,
    Real.one_lt_rpow ?_ hδ⟩ <;> unfold intensity <;> linarith
lemma bin_lim_from_poisson (hPPP : PPPBasic μ) (hU : UniformBasic U) (hPair : PairData μ U) (hd : 1≤d)
    {m : ℕ→ℕ} {a : ℝ} (hlo : TourLimit μ (sideD d (-1)) m a) (hhi : TourLimit μ (sideD d 1) m a) : BinTourLimit U m a := by
  constructor
  · intro b hb
    obtain ⟨x,hbx,hxa⟩ := exists_between hb
    apply scaled_upper_zero (kD_lim d 1) hbx (kD_err hd (Or.inl rfl)) (hhi.1 x hxa)
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    letI : IsProbabilityMeasure (U n (rootSide d n)) := hU.prob _ _
    refine ⟨measureReal_nonneg,?_⟩
    intro hk
    have H := bin_upper μ U hPPP hPair hd (show 0<n by omega) (kD_sign hd hn).2.2 (m n) b
    exact H.trans (add_le_add (tour_mono μ _ _ hk) le_rfl)
  · intro b hb
    obtain ⟨x,hax,hxb⟩ := exists_between hb
    apply scaled_lower_one (kD_lim d (-1)) hxb (kD_err hd (Or.inr rfl)) (hlo.2 x hax)
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    letI : IsProbabilityMeasure (U n (rootSide d n)) := hU.prob _ _
    refine ⟨measureReal_le_one,?_⟩
    intro hk
    have H := bin_lower μ U hPPP hPair hd (show 0<n by omega) (kD_sign hd hn).1 (kD_sign hd hn).2.1 (m n) b
    have H' := tour_mono μ (sideD d (-1) n) (m n) hk
    exact H'.trans (sub_le_iff_le_add.mp H)
variable {K v c g : ℝ} {J : ℝ→ℝ}
variable (hPPP : PPPBasic μ) (hM : MomentData μ K v) (hd : 1≤d)
variable (hA : AKOpen μ c) (hV : VergesData μ g J)
variable (hU : UniformBasic U) (hPair : PairData μ U)
lemma log_nat_ne : ∀ᶠ n : ℕ in atTop, Real.log n≠0 := by
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  exact (Real.log_pos (by exact_mod_cast (show 1<n by omega))).ne'
lemma cast_nat_ne : ∀ᶠ n : ℕ in atTop, (n:ℝ)≠0 := by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact Nat.cast_ne_zero.mpr hn.ne'
include μ hPPP hM hd hV hU hPair in
theorem bin_zero {m : ℕ→ℕ} (hm : Tendsto m atTop atTop)
    (h : Tendsto (fun n => (m n:ℝ)/Real.log n) atTop (𝓝 0)) : BinTourLimit U m 0 := by
  have H (u : ℝ) (hu : u=1 ∨ u= -1) : TourLimit μ (sideD d u) m 0 :=
    poisson_zero μ hPPP hM hd hV (side_lim u hd) hm (transfer_finite log_nat_ne (log_side hd hu) h)
  exact bin_lim_from_poisson μ U hPPP hU hPair hd (H (-1) (Or.inr rfl)) (H 1 (Or.inl rfl))
include μ hPPP hM hd hA hV hU hPair in
theorem bin_finite {m : ℕ→ℕ} (hm : Tendsto m atTop atTop) {q a : ℝ} (hq : 0<q)
    (ha : a∈Ioo 0 c) (he : rate J a=1/q)
    (h : Tendsto (fun n => (m n:ℝ)/Real.log n) atTop (𝓝 q)) : BinTourLimit U m a := by
  have H (u : ℝ) (hu : u=1 ∨ u= -1) : TourLimit μ (sideD d u) m a :=
    poisson_finite μ hPPP hM hd hA hV (side_lim u hd) hm hq ha he (transfer_finite log_nat_ne (log_side hd hu) h)
  exact bin_lim_from_poisson μ U hPPP hU hPair hd (H (-1) (Or.inr rfl)) (H 1 (Or.inl rfl))
include μ hPPP hM hd hA hV hU hPair in
theorem bin_infty (hS : SelectionData μ U) {cf : ℝ→ℝ} (hF : AKFraction U c cf)
    {m : ℕ→ℕ} (hm : Tendsto m atTop atTop) (hv : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 0))
    (h : Tendsto (fun n => (m n:ℝ)/Real.log n) atTop atTop) : BinTourLimit U m c := by
  have H (u : ℝ) (hu : u=1 ∨ u= -1) : TourLimit μ (sideD d u) m c :=
    poisson_infty μ hPPP hM hd hA hV U hU hS hF (side_lim u hd) hm
      (transfer_finite cast_nat_ne (vol_side hd hu) hv) (transfer_infinite log_nat_ne (log_side hd hu) h)
  exact bin_lim_from_poisson μ U hPPP hU hPair hd (H (-1) (Or.inr rfl)) (H 1 (Or.inl rfl))
end
end AK
