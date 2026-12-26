import PS.Calculus

/-! Profiles on the half segment, parametrized by twice the original coordinate. -/
noncomputable section
namespace PS
open Set MeasureTheory

def Slopes (u : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ ⦃x y⦄, a ≤ x → x ≤ y → y ≤ b → u x ≤ u y ∧ u y - u x ≤ y-x

structure Profile (u : ℝ → ℝ) : Prop where
  zero : u 0 = 0
  slopes : Slopes u 0 1

variable {u v : ℝ → ℝ} {a b c d : ℝ}

lemma Slopes.congr (h : Slopes u a b) (he : EqOn u v (Icc a b)) : Slopes v a b := by
  intro x y hx hxy hy
  rw [← he ⟨hx, hxy.trans hy⟩, ← he ⟨hx.trans hxy, hy⟩]
  exact h hx hxy hy

lemma Slopes.join (h : Slopes u a b) (k : Slopes u b c) : Slopes u a c := by
  intro x y hx hxy hy
  rcases le_total y b with l|l
  · exact h hx hxy l
  rcases le_total b x with r|r
  · exact k r hxy hy
  obtain ⟨p,q⟩ := h hx r le_rfl
  obtain ⟨m,n⟩ := k le_rfl l hy
  exact ⟨p.trans m, by linarith⟩

lemma Slopes.cont (h : Slopes u a b) : ContinuousOn u (Icc a b) := by
  suffices LipschitzOnWith 1 u (Icc a b) from this.continuousOn
  rw [lipschitzOnWith_iff_dist_le_mul]
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total x y with l|l
  · obtain ⟨m,n⟩ := h hx l hy'
    rw [abs_of_nonpos (sub_nonpos.mpr m), abs_of_nonpos (sub_nonpos.mpr l)]
    linarith
  · obtain ⟨m,n⟩ := h hy l hx'
    rw [abs_of_nonneg (sub_nonneg.mpr m), abs_of_nonneg (sub_nonneg.mpr l)]
    exact n

lemma Profile.range (p : Profile u) (ha : 0 ≤ a) (hb : a ≤ 1) :
    0 ≤ u a ∧ u a ≤ a := by
  simpa [p.zero] using p.slopes (show (0:ℝ) ≤ 0 from le_rfl) ha hb

lemma Profile.int (p : Profile u) (ha : 0 ≤ a) (h : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable u volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc h (p.slopes.cont.mono (Icc_subset_Icc ha hb))

lemma Profile.eint (p : Profile u) (ha : 0 ≤ a) (h : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (energy u) volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc h
  have hc : ContinuousOn u (Icc a b) := p.slopes.cont.mono (Icc_subset_Icc ha hb)
  unfold energy G
  fun_prop

lemma G_lip {x y z : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) : |G x y - G x z| ≤ 36*|y-z| := by
  let k := (8*x-4) + (4*x-12)*(y+z) - 8/3*(y^2+y*z+z^2)
  have hk : |k| ≤ 36 := by
    unfold k
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg hx (add_nonneg hy hz), mul_le_mul_of_nonneg_right hy' hz]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg (show 4*x-12 ≤ 0 by linarith)
        (add_nonneg hy hz), mul_nonneg hy hz]
  rw [show G x y - G x z = k*(y-z) by unfold G k; ring, abs_mul]
  exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)

lemma int_error (h : a ≤ b) (hu : IntervalIntegrable u volume a b)
    (hv : IntervalIntegrable v volume a b) (he : ∀ x ∈ Icc a b, |u x - v x| ≤ d) :
    |(∫ t in a..b, u t) - ∫ t in a..b, v t| ≤ d*(b-a) := by
  rw [← intervalIntegral.integral_sub hu hv, ← Real.norm_eq_abs,
    ← abs_of_nonneg (sub_nonneg.mpr h)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le h]
  intro t ht
  exact (Real.norm_eq_abs _).trans_le (he t (Ioc_subset_Icc_self ht))

lemma energy_error (p : Profile u) (ha : 0 ≤ a) (h : a ≤ b) (hb : b ≤ 1)
    (hv : ContinuousOn v (Icc a b))
    (he : ∀ x ∈ Icc a b, 0 ≤ v x ∧ v x ≤ 1 ∧ |v x - u x| ≤ d) :
    |(∫ t in a..b, energy v t) - ∫ t in a..b, energy u t| ≤ 36*d*(b-a) := by
  refine int_error h (ContinuousOn.intervalIntegrable_of_Icc h ?_) (p.eint ha h hb) ?_
  · unfold energy G; fun_prop
  · intro t ht
    obtain ⟨hl,hr,herr⟩ := he t ht
    have h₁ := ha.trans ht.1
    have h₂ := ht.2.trans hb
    obtain ⟨pl,pr⟩ := p.range h₁ h₂
    exact (G_lip h₁ h₂ hl hr pl (pr.trans h₂)).trans (by gcongr)

end PS
