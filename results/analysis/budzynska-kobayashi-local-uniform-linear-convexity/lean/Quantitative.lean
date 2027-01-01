import Slack
import Propagate
open Set Metric
namespace BK
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

def rho (R₁ R₃ : ℝ) : ℝ := Real.tanh (R₁+R₃)
def sep (R₁ R₂ R₃ e₁ : ℝ) : ℝ := (1-rho R₁ R₃)*Real.tanh (e₁*R₂)
def bigM (R₁ δ : ℝ) : ℝ := R₁+Real.artanh (1-δ)
def largeS (R₁ R₃ δ : ℝ) : ℝ := (1+max (Real.tanh R₃) (Real.tanh (bigM R₁ δ)))/2
def smallA (R₁ R₃ δ : ℝ) : ℝ := Real.tanh (bigM R₁ δ)/largeS R₁ R₃ δ
def contraction (R₁ R₃ δ : ℝ) : ℝ := rise (smallA R₁ R₃ δ) (rise (Real.tanh R₃) (largeS R₁ R₃ δ))
def D (R₁ R₃ δ : ℝ) : ℝ := 1-contraction R₁ R₃ δ

lemma sep_pos_lt_one {R₁ R₂ R₃ e₁ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hR₃ : R₂ ≤ R₃) (he₁ : 0 < e₁) : 0 < sep R₁ R₂ R₃ e₁ ∧ sep R₁ R₂ R₃ e₁ < 1 := by
  have hn := tanh_nonneg (show 0 ≤ R₁+R₃ by linarith)
  have ht := Real.tanh_lt_one (R₁+R₃)
  have hp := tanh_pos (mul_pos he₁ hR₂)
  have hp' := Real.tanh_lt_one (e₁*R₂)
  unfold sep rho
  exact ⟨mul_pos (sub_pos.mpr ht) hp, calc
    (1-Real.tanh (R₁+R₃))*Real.tanh (e₁*R₂) ≤ 1*Real.tanh (e₁*R₂) :=
      mul_le_mul_of_nonneg_right (by linarith) hp.le
    _ < 1 := by simpa using hp'⟩

lemma separation (hD : DTV X) {z x y : X} (hz : z ∈ B X) (hx : x ∈ B X) (hy : y ∈ B X)
    {R₁ R₂ R₃ e₁ R : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hR₃ : R₂ ≤ R₃) (he₁ : 0 < e₁)
    (hRlo : R₂ ≤ R) (hRhi : R ≤ R₃) (hz0 : kob 0 z ≤ R₁)
    (hzx : kob z x ≤ R) (hsep : e₁*R ≤ kob x y) :
    sep R₁ R₂ R₃ e₁ ≤ ‖x-y‖ := by
  have hrad : ‖x‖ ≤ rho R₁ R₃ := by
    have hh := kob_triangle hD zero_B hz hx
    rw [radial hD hx] at hh
    exact le_tanh_of_artanh_le (norm_nonneg _) (mem_B.mp hx) (by linarith)
  have hv : 0 < 1-‖x‖ := sub_pos.mpr (mem_B.mp hx)
  have ht := tanh_pos (mul_pos he₁ hR₂)
  have ht' := Real.tanh_lt_one (e₁*R₂)
  by_contra! h
  change ‖x-y‖ < (1-rho R₁ R₃)*Real.tanh (e₁*R₂) at h
  have hh : ‖y-x‖ < (1-‖x‖)*Real.tanh (e₁*R₂) := by
    rw [norm_sub_rev y x]
    exact h.trans_le (mul_le_mul_of_nonneg_right (by linarith) ht.le)
  have hi : ‖y-x‖ < 1-‖x‖ := hh.trans (by nlinarith [mul_pos hv (sub_pos.mpr ht')])
  have hg := affine_disk_bound hx hy hi
  have hratio : ‖y-x‖/(1-‖x‖) < Real.tanh (e₁*R₂) := by rw [div_lt_iff₀ hv]; simpa [mul_comm] using hh
  have ha := Real.artanh_lt_artanh_iff
    (show ‖y-x‖/(1-‖x‖) ∈ Ioo (-1:ℝ) 1 from ⟨by linarith [div_nonneg (norm_nonneg (y-x)) hv.le],hratio.trans ht'⟩)
    (show Real.tanh (e₁*R₂) ∈ Ioo (-1:ℝ) 1 from ⟨by linarith,ht'⟩)
  have hb' := ha.mpr hratio
  rw [Real.artanh_tanh] at hb'
  nlinarith [mul_le_mul_of_nonneg_left hRlo he₁.le]

lemma constants {R₁ R₃ δ : ℝ} (hR₁ : 0 < R₁) (hR₃ : 0 < R₃) (hδ : 0 < δ) (hδ' : δ < 1) :
    0 ≤ Real.tanh (bigM R₁ δ) ∧
    Real.tanh R₃ < largeS R₁ R₃ δ ∧
    Real.tanh (bigM R₁ δ) < largeS R₁ R₃ δ ∧
    largeS R₁ R₃ δ < 1 ∧
    0 ≤ smallA R₁ R₃ δ ∧ smallA R₁ R₃ δ < 1 ∧
    0 ≤ contraction R₁ R₃ δ ∧ contraction R₁ R₃ δ < 1 := by
  have hm : 0 ≤ bigM R₁ δ := by unfold bigM; linarith [Real.artanh_nonneg (sub_nonneg.mpr hδ'.le)]
  have ht := tanh_nonneg hm
  have hb := tanh_pos hR₃
  have hb' := Real.tanh_lt_one R₃
  have ht' := Real.tanh_lt_one (bigM R₁ δ)
  have hh : max (Real.tanh R₃) (Real.tanh (bigM R₁ δ)) < 1 := by
    rcases le_total (Real.tanh R₃) (Real.tanh (bigM R₁ δ)) with H | H
    · simpa only [max_eq_right H] using ht'
    · simpa only [max_eq_left H] using hb' 
  have hs₁ : Real.tanh R₃ < largeS R₁ R₃ δ := by unfold largeS; linarith [le_max_left (Real.tanh R₃) (Real.tanh (bigM R₁ δ))]
  have hs₂ : Real.tanh (bigM R₁ δ) < largeS R₁ R₃ δ := by unfold largeS; linarith [le_max_right (Real.tanh R₃) (Real.tanh (bigM R₁ δ))]
  have hs₃ : largeS R₁ R₃ δ < 1 := by unfold largeS; linarith
  have hsp := hb.trans hs₁
  have hA : 0 ≤ smallA R₁ R₃ δ := div_nonneg ht hsp.le
  have hA' : smallA R₁ R₃ δ < 1 := (div_lt_one hsp).mpr hs₂
  have hq := rise_nonneg hb.le hsp.le
  have hq' := rise_lt_one hb.le hsp.le hb' hs₃
  exact ⟨ht,hs₁,hs₂,hs₃,hA,hA',rise_nonneg hA hq,rise_lt_one hA hq hA' hq'⟩

/-- The actual quantitative midpoint theorem. Its modulus input is only
the norm-ball midpoint deficit at the explicit separation scale. -/
theorem quantitative (hD : DTV X) {R₁ R₂ R₃ e₁ δ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hR₃ : R₂ ≤ R₃) (he₁ : 0 < e₁)
    (hδ : 0 < δ) (hδ' : δ < 1)
    (hmod : ∀ u v : X, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → sep R₁ R₂ R₃ e₁ ≤ ‖u-v‖ → ‖mid u v‖ ≤ 1-δ) :
    0 < D R₁ R₃ δ ∧
    ∀ z ∈ B X, ∀ x ∈ B X, ∀ y ∈ B X, ∀ R ∈ Icc R₂ R₃,
      kob 0 z ≤ R₁ → kob z x ≤ R → kob z y ≤ R → e₁*R ≤ kob x y →
      kob z (mid x y) ≤ (1-D R₁ R₃ δ)*R := by
  obtain ⟨ht,hs₁,hs₂,hs₃,hA,hA',hlam,hlam'⟩ := constants hR₁ (hR₂.trans_le hR₃) hδ hδ'
  refine ⟨sub_pos.mpr hlam', ?_⟩
  intro z hz x hx y hy R hR hz0 hzx hzy hxy
  have hRp := hR₂.trans_le hR.1
  let r := Real.tanh R
  let b := Real.tanh R₃
  let s := largeS R₁ R₃ δ
  let M := bigM R₁ δ
  let a := smallA R₁ R₃ δ
  let lam := contraction R₁ R₃ δ
  have hr : 0 < r := tanh_pos hRp
  have hrb : r ≤ b := tanh_le_iff.mpr hR.2
  have hrs : r < s := hrb.trans_lt hs₁
  have hsp : 0 < s := hr.trans hrs
  obtain ⟨f,hf,hf0,hfr⟩ := disk_at_radius hD hz hx hRp hzx
  obtain ⟨g,hg,hg0,hgr⟩ := disk_at_radius hD hz hy hRp hzy
  let H : ℂ → X := fun ζ => mid (f ζ) (g ζ)
  have hH : DiskMap H := mid_disk hf hg
  have hH0 : H 0 = z := by simp [H,hf0,hg0]
  have hHr : H (↑r) = mid x y := by simpa only [H,r,hfr,hgr]
  have hsep := separation hD hz hx hy hR₁ hR₂ hR₃ he₁ hR.1 hR.2 hz0 hzx hxy
  obtain ⟨ξ,hξ,hξδ⟩ := circle_slack hf hg hr.le hrs hs₃
    (show sep R₁ R₂ R₃ e₁ ≤ ‖f (↑r)-g (↑r)‖ by
      change sep R₁ R₂ R₃ e₁ ≤ ‖f (↑(Real.tanh R))-g (↑(Real.tanh R))‖
      rw [hfr,hgr]
      exact hsep) hmod
  have hξB : ξ ∈ B ℂ := mem_B.mpr (hξ.trans_lt hs₃)
  have hξH := hH.2 hξB
  have hdist : kob z (H ξ) ≤ M := slack_distance hD hz hξH hz0 hδ hδ' hξδ
  have hmid := mid_B hx hy
  rw [← cara_eq_kob hD hz hmid]
  have hd : (1-D R₁ R₃ δ)*R = lam*R := by unfold D lam; ring
  rw [hd]
  apply csSup_le
  · obtain ⟨ψ,hψ,hψ0,hψy⟩ := hD.2 z hz (mid x y) hmid
    exact ⟨_,ψ,hψ,hψ0,hψy.symm⟩
  rintro t ⟨ψ,hψ,hψ0,rfl⟩
  let h := ψ ∘ H
  have hh : ScalarMap h := ⟨hψ.1.comp hH.1 hH.2,hψ.2.comp hH.2⟩
  have hh0 : h 0 = 0 := by simp [h,hH0,hψ0]
  have hξa : ‖h ξ‖ ≤ a*s := by
    have H' := scalar_contract hD hz hξH hψ hψ0
    have hc := H'.trans (tanh_le_iff.mpr hdist)
    change ‖h ξ‖ ≤ Real.tanh M at hc
    have he : a*s = Real.tanh M := by
      change Real.tanh (bigM R₁ δ)/largeS R₁ R₃ δ*largeS R₁ R₃ δ = Real.tanh (bigM R₁ δ)
      exact div_mul_cancel₀ _ hsp.ne'
    exact hc.trans_eq he.symm
  have hp := propagate hh hh0 hr hrb hs₁ hs₃ hA hA' hξ hξa
  change ‖ψ (H (↑r))‖ ≤ lam*r at hp
  rw [hHr] at hp
  have hr' : r < 1 := Real.tanh_lt_one _
  have hprod : lam*r < 1 := (mul_le_mul_of_nonneg_right hlam'.le hr.le).trans_lt (by simpa using hr')
  calc
    Real.artanh ‖ψ (mid x y)‖ ≤ Real.artanh (lam*r) :=
      Real.artanh_le_artanh (by linarith [norm_nonneg (ψ (mid x y))]) hprod hp
    _ ≤ lam*Real.artanh r := artanh_scale hlam hlam'.le hr.le hr'
    _ = lam*R := by change lam*Real.artanh (Real.tanh R) = lam*R; rw [Real.artanh_tanh]

#print axioms quantitative
end
end BK
