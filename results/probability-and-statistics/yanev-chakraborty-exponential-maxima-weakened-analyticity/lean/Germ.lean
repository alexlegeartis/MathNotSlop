import Remainder
open MeasureTheory Set Filter
open scoped Interval
noncomputable section
namespace Maxima

def LocalAE (f g : ℝ → ℝ) (A : ℝ) : Prop :=
  f =ᵐ[volume.restrict (Icc (0:ℝ) A)] g

theorem ratio_choice {p : ℝ} (hp : 0 < p) (N : ℕ) :
    ∃ e, 0 < e ∧ e < p ∧ (p+e)^N ≤ 2*(p-e)^N := by
  let D := fun e => 2*(p-e)^N - (p+e)^N
  have hc : Continuous D := by dsimp [D]; fun_prop
  have hp0 : 0 < D 0 := by
    dsimp [D]; simp only [sub_zero,add_zero]
    linarith [pow_pos hp N]
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp
      (show ContinuousAt D 0 from hc.continuousAt) (D 0) hp0
  let e := min δ p / 2
  have hm : 0 < min δ p := by positivity
  have he : 0 < e := by dsimp [e]; positivity
  have hlt : e < min δ p := by dsimp [e]; linarith
  have hh' := hh (show dist e 0 < δ by
    rw [Real.dist_eq,sub_zero,abs_of_pos he]
    exact hlt.trans_le (min_le_left _ _))
  rw [Real.dist_eq,abs_lt] at hh'
  exact ⟨e,he,hlt.trans_le (min_le_right _ _),by dsimp [D] at hh'; linarith⟩

theorem primitive_small {h : ℝ → ℝ} (hh : Continuous h) (h0 : h 0=0)
    {k : ℕ} (small : SmallAt h k) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x : ℝ, 0 < x → x < δ → H h x ≤ ε*x^(k+1) := by
  intro ε he
  obtain ⟨δ,hδ,hs⟩ := small ε he
  refine ⟨δ,hδ,?_⟩
  intro x hx hxd
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) x) : h t ≤ ε*x^k := by
    by_cases hz : t=0
    · subst t; rw [h0]; positivity
    have hh' := hs t (lt_of_le_of_ne ht.1 (Ne.symm hz)) (ht.2.trans_lt hxd)
    rw [abs_le] at hh'
    exact hh'.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 _) he.le)
  calc
    H h x ≤ ∫ t in (0:ℝ)..x, ε*x^k :=
      intervalIntegral.integral_mono_on hx.le (hh.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) hb
    _ = _ := by simp [pow_succ, mul_assoc, mul_comm, mul_left_comm]

theorem germ_of_flat {m : ℕ} (hm : 1 ≤ m) (r : ℕ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) {p A : ℝ}
    (hp : 0 < p) (hf0 : f 0=p) (hg0 : g 0=p) (hA : 0 < A)
    (ord : ∀ t ∈ Icc (0:ℝ) A, g t ≤ f t)
    (eqf : IdAt m (r+1) f A) (eqg : IdAt m (r+1) g A)
    (small : SmallAt (fun t=>f t-g t) (Cut (m+r+1))) :
    ∃ S, 0 < S ∧ S ≤ A ∧ LocalAE f g S := by
  let d := m+r+1
  let c := CScale d
  let C := BoundC d
  let h := fun t => f t-g t
  have hd : 1 < d := by omega
  have hc := scale_props hd
  have hc1 : 1 < c := hc.1
  have hcd : c < d := hc.2.1
  have hcp : 0 < c := by linarith
  have hdp : 0 < (d:ℝ) := by positivity
  obtain ⟨e,he,hep,hrat⟩ := ratio_choice hp (m+r)
  obtain ⟨B,hB,hBA,hbox⟩ := near_box hf hg hf0 hg0 hA he ord
  let S := c*(B/d)
  have hS : 0 < S := by dsimp [S]; positivity
  have hSB : S ≤ B := by
    dsimp [S]
    calc
      c * (B/(d:ℝ)) ≤ d*(B/(d:ℝ)) :=
        mul_le_mul_of_nonneg_right hcd.le (by positivity)
      _ = B := by field_simp
  have hh := hf.sub hg
  have h0 : h 0=0 := by simp [h,hf0,hg0]
  have hn : ∀ x, 0 < x → x ≤ S → 0 ≤ H h x := by
    intro x hx hxs
    exact intervalIntegral.integral_nonneg hx.le (fun t ht =>
      sub_nonneg.mpr (ord t ⟨ht.1,ht.2.trans (hxs.trans (hSB.trans hBA))⟩))
  have hs : ∀ x, 0 < x → x ≤ S → H h x ≤ C*H h (x/c) := by
    intro x hx hxs
    let z := x/c
    have hz : 0 < z := by dsimp [z]; positivity
    have hb : (d:ℝ)*z ≤ B := by
      change x ≤ c*(B/(d:ℝ)) at hxs
      have hh := (div_le_iff₀ hcp).mpr (by simpa only [mul_comm] using hxs : x ≤ B/(d:ℝ)*c)
      exact (le_div_iff₀ hdp).mp hh |> (fun h => by simpa only [mul_comm] using h)
    have heqf : IdAt m (r+1) f B := fun z hz hzb => eqf z hz (hzb.trans hBA)
    have heqg : IdAt m (r+1) g B := fun z hz hzb => eqg z hz (hzb.trans hBA)
    have hstep := dilation_step hm r hf hg (sub_pos.mpr hep) hbox heqf heqg hrat hz hb
    change H h (c*z) ≤ C*H h z at hstep
    have hcx : c*z=x := by dsimp [z]; field_simp
    rw [hcx] at hstep
    exact hstep
  have ho := primitive_small hh h0 small
  have hz0 := MaximaThreshold.vanish (H h) c C S (Cut d+1) hc1 (cutoff_bound hd) hS hn hs ho
  have hnon : 0 ≤ᵐ[volume.restrict (Icc (0:ℝ) S)] h := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact sub_nonneg.mpr (ord t ⟨ht.1,ht.2.trans (hSB.trans hBA)⟩)
  have hi : IntegrableOn h (Icc (0:ℝ) S) := hh.continuousOn.integrableOn_compact isCompact_Icc
  have hzero : (∫ x in Icc (0:ℝ) S, h x)=0 := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hS.le]
    exact hz0
  have heq := (integral_eq_zero_iff_of_nonneg_ae hnon hi).mp hzero
  refine ⟨S,hS,hSB.trans hBA,?_⟩
  filter_upwards [heq] with t ht
  exact sub_eq_zero.mp ht

theorem signed_germ {m : ℕ} (hm : 1 ≤ m) (r : ℕ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) {p A : ℝ}
    (hp : 0 < p) (hf0 : f 0=p) (hg0 : g 0=p) (hA : 0 < A)
    (ord : ∀ t ∈ Icc (0:ℝ) A, g t ≤ f t)
    (eqf : IdAt m (r+1) f A) (eqg : IdAt m (r+1) g A)
    {a : ℕ → ℝ} (h0 : a 0=0) (h1 : a 1=0)
    (tay : ∀ j ≤ Cut (m+r+1), SmallAt
      (fun x => f x-g x-∑ i ∈ Finset.range (j+1), a i*x^i) j) :
    ∃ S, 0 < S ∧ S ≤ A ∧ LocalAE f g S :=
  germ_of_flat hm r hf hg hp hf0 hg0 hA ord eqf eqg
    (peel tay h0 h1 (fun j hj _ b hb hsmall =>
      no_lead hm r hf hg hp hf0 hg0 hA ord eqf eqg hj hb hsmall))

end Maxima
