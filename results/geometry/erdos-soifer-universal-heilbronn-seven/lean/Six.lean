import Design
import Wedges
noncomputable section
open Set MeasureTheory
namespace Soifer

theorem regular_mem {K : Set Pt} (H : Hex K) (i : Fin 6) : regular i ∈ K := by
  fin_cases i
  · exact H.a.1
  · exact H.b.1
  · exact H.c.1
  · exact H.d.1
  · exact H.e.1
  · exact H.f.1

/-- A conservative explicit common gap. -/
def gap : ℝ := 1/10000000000

theorem normalized_six {K : Set Pt} (H : Hex K)
    {α : ℝ} (hi : α ≤ 1/9+gap) :
    ∃ p : Fin 6 → Pt, (∀ i, p i ∈ K) ∧ Large (volume.real K * α) p := by
  have hi' := mul_le_mul_of_nonneg_left hi (measureReal_nonneg (μ := volume) (s := K))
  unfold gap at hi'
  rcases le_total (9-1/10000000) (2*volume.real K) with h|h
  · obtain ⟨a,ha,b,hb,c,hc,abc⟩ := large_triangle H h
    refine ⟨fun i => place a (b-a) (c-a) (design i), ?_, ?_⟩
    · intro i
      exact tri_sub H.convex ha hb hc ⟨_,design_mem i,rfl⟩
    intro i j k ij jk
    rw [br_place,abs_mul,show det (b-a) (c-a) = br a b c from rfl,
      abs_of_pos (by linarith : 0 < br a b c)]
    have m := mul_le_mul_of_nonneg_left (design_area i j k ij jk)
      (show 0 ≤ br a b c by linarith)
    linarith only [m,abc,volume_bound H,hi']
  · refine ⟨regular,regular_mem H,?_⟩
    intro i j k ij jk
    linarith only [h,hi',regular_area i j k ij jk]

theorem six {K : Set Pt} (H : Body K) (unit : volume K = 1)
    {α : ℝ} (hi : α ≤ 1/9+gap) :
    ∃ p : Fin 6 → Pt, (∀ i, p i ∈ K) ∧ Large α p := by
  obtain ⟨o,u,v,d,h⟩ := inscribe H
  let L := place o u v ⁻¹' K
  have eq : det u v * volume.real L = 1 := by
    have sur : Function.Surjective (place o u v) := place_surj d.ne'
    have e := volR_place o u v L
    rw [show place o u v '' L = K from image_preimage_eq K sur, abs_of_pos d] at e
    rw [← e,measureReal_def,unit]; simp
  obtain ⟨q,hq,hq'⟩ := normalized_six h hi
  refine ⟨fun i => place o u v (q i),fun i => hq i,?_⟩
  intro i j k hij hjk
  rw [br_place,abs_mul,abs_of_pos d]
  have e : 2*α = det u v*(2*(volume.real L*α)) := by
    calc
      _ = 2*α*(det u v*volume.real L) := by rw [eq,mul_one]
      _ = _ := by ring
  rw [e]
  exact mul_lt_mul_of_pos_left (hq' i j k hij hjk) d

end Soifer
