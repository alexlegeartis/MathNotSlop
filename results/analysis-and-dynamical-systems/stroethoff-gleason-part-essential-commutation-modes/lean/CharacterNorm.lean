import Base
import Mathlib.Analysis.Analytic.Constructions
open Set Filter Complex
noncomputable section
namespace Stroethoff
/-- Algebraic characters of this concrete H∞ are automatically bounded, so
the pointwise topology is exactly the usual weak-star character topology.
No corona theorem is needed for this identification. -/
lemma char_bound_direct (f:HInf) (B:ℝ) (hb:∀ z:Disk,‖hv f z‖≤B) (m:M) : ‖m f‖≤B := by
  by_contra! h
  let c : ℂ := m f
  let r : ℝ := ‖c‖-B
  have hr : 0<r := sub_pos.mpr h
  have H (z:ℂ) (hz:z∈D) : r≤‖hfExt f z-c‖ := by
    have H0 : ‖hfExt f z‖≤B := by simpa [hfExt,extendF,hz,hv] using hb ⟨z,hz⟩
    have he := norm_sub_norm_le c (hfExt f z)
    rw [norm_sub_rev] at he
    dsimp [r]; linarith
  have hn (z:ℂ) (hz:z∈D) : hfExt f z-c≠0 := norm_ne_zero_iff.mp (ne_of_gt (hr.trans_le (H z hz)))
  let q : ℂ→ℂ := fun z=>(hfExt f z-c)⁻¹
  have ha : AnalyticOnNhd ℂ q D := by
    intro z hz
    exact ((hf_analytic f z hz).sub analyticAt_const).inv (hn z hz)
  have hq : ∃ K:ℝ,∀ z∈D, ‖q z‖≤K := by
    refine ⟨r⁻¹,fun z hz=>?_⟩
    change ‖(hfExt f z-c)⁻¹‖≤r⁻¹
    rw [norm_inv]
    exact (inv_le_inv₀ (hr.trans_le (H z hz)) hr).2 (H z hz)
  let Q := fromAnalytic q ha hq
  have he : (f-algebraMap ℂ HInf c)*Q=1 := by
    apply Subtype.ext
    funext z
    change (hv f z-c)*(hfExt f z.val-c)⁻¹=1
    rw [←hfExt_disk f z,mul_inv_cancel₀ (hn _ z.property)]
  have J := congrArg (fun a:HInf=>m a) he
  simp [c,map_mul,map_sub] at J
end Stroethoff
