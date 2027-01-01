import HolDisk
import Mathlib.Analysis.Complex.RemovableSingularity
open Set Metric
open scoped Topology
namespace BK
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

lemma slope_norm {h : ℂ → ℂ} (h0 : h 0 = 0) {t : ℂ} (ht : t ≠ 0) :
    ‖dslope h 0 t‖ = ‖h t‖/‖t‖ := by
  rw [dslope_of_ne _ ht,slope_def_module,h0,sub_zero,sub_zero,norm_smul,norm_inv,div_eq_inv_mul]

/-- Holomorphic quotient h/ζ with the removable value at zero. A single
strict interior margin at ξ bounds its value at r by Schwarz–Pick. -/
lemma propagate {h : ℂ → ℂ} (hh : ScalarMap h) (h0 : h 0 = 0)
    {r b s a : ℝ} (hr : 0 < r) (hrb : r ≤ b) (hbs : b < s) (hs : s < 1)
    (ha : 0 ≤ a) (ha' : a < 1) {ξ : ℂ} (hξ : ‖ξ‖ = s)
    (hξa : ‖h ξ‖ ≤ a*s) :
    ‖h (↑r)‖ ≤ rise a (rise b s)*r := by
  have hb : 0 ≤ b := hr.le.trans hrb
  have hsp : 0 < s := (hr.trans_le hrb).trans hbs
  have hr' : r < 1 := hrb.trans_lt (hbs.trans hs)
  have hrd : inDisk (↑r:ℂ) := by simpa [inDisk,abs_of_nonneg hr.le] using hr'
  have hξd : inDisk ξ := hξ.trans_lt hs
  have hξ0 : ξ ≠ 0 := norm_pos_iff.mp (hξ.symm ▸ hsp)
  have hr0 : (↑r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let F : ℂ → ℂ := dslope h 0
  have hF : DifferentiableOn ℂ F (B ℂ) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds (0:ℂ) zero_lt_one)).mpr hh.1
  have hm : MapsTo h (ball (0:ℂ) 1) (closedBall (h 0) 1) := by
    rw [h0]
    exact hh.2.mono_right ball_subset_closedBall
  have hFn : ∀ t ∈ B ℂ, ‖F t‖ ≤ 1 := by
    intro t ht
    simpa [F] using Complex.norm_dslope_le_div_of_mapsTo_ball hh.1 hm ht
  have hFa : ‖F ξ‖ ≤ a := by
    change ‖dslope h 0 ξ‖ ≤ a
    rw [slope_norm h0 hξ0,hξ,div_le_iff₀ hsp]
    exact hξa
  have hFm : MapsTo F (B ℂ) (B ℂ) := by
    intro t ht
    rw [mem_B]
    by_contra! h
    have he := le_antisymm (hFn t ht) h
    have hMax : IsMaxOn (norm ∘ F) (B ℂ) t := by
      intro v hv
      change ‖F v‖ ≤ ‖F t‖
      rw [he]; exact hFn v hv
    have heq := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
      (convex_ball (0:ℂ) 1).isPreconnected isOpen_ball hF ht hMax (mem_B.mpr hξd)
    change ‖F ξ‖ = ‖F t‖ at heq
    linarith
  have hFrd : inDisk (F (↑r)) := mem_B.mp (hFm (mem_B.mpr hrd))
  have hFξd : inDisk (F ξ) := mem_B.mp (hFm (mem_B.mpr hξd))
  have hq : pseudo (F (↑r)) (F ξ) ≤ rise b s := by
    have H := (disk_pick hF hFm hrd hξd).trans (pseudo_le hrd hξd)
    have hnr : ‖(↑r:ℂ)‖ = r := by simp [abs_of_nonneg hr.le]
    rw [hnr,hξ] at H
    exact H.trans (rise_mono_left hrb hr.le hsp.le hs.le)
  have hlam : ‖F (↑r)‖ ≤ rise a (rise b s) := by
    calc
      ‖F (↑r)‖ ≤ rise ‖F ξ‖ (pseudo (F (↑r)) (F ξ)) := radial_bound hFrd hFξd
      _ ≤ rise a (pseudo (F (↑r)) (F ξ)) :=
        rise_mono_left hFa (norm_nonneg _) (pseudo_nonneg _ _) (pseudo_lt_one hFrd hFξd).le
      _ ≤ rise a (rise b s) := rise_mono_right hq (pseudo_nonneg _ _) ha ha'.le
  change ‖dslope h 0 (↑r)‖ ≤ rise a (rise b s) at hlam
  rw [slope_norm h0 hr0,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.le,div_le_iff₀ hr] at hlam
  exact hlam

#print axioms propagate
end
end BK
