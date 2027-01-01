import Mirrors
import Ell
import Mathlib.Tactic.Module
namespace Larman
noncomputable section

theorem not_BodyRev : ¬ BodyRev K := by
  rintro ⟨v,u,hu,H⟩
  let r := v-(dot v u) • u
  have hr : dot r u = 0 := by simp [r,hu]
  let S : Set V := K ∩ {x | dot x u = 0}
  have hz : (0:V) ∈ S := ⟨zero_mem,by simp⟩
  have hrad (x : V) (hx : dot x u = 0) : radial v u x = x-r := by
    unfold radial r
    rw [dot_sub_left,hx,zero_sub,neg_smul]
    rfl
  have hcent (x : V) (hx : x ∈ S) : (2:ℝ) • r - x ∈ S := by
    have hxu : dot x u = 0 := hx.2
    have hyu : dot ((2:ℝ) • r-x) u = 0 := by simp [hr,hxu]
    refine ⟨?_,hyu⟩
    apply (H x ((2:ℝ) • r-x) ?_ ?_).mp hx.1
    · simp [dot_sub_left,hxu,hyu]
    · rw [hrad x hxu,hrad _ hyu,show (2:ℝ) • r-x-r = -(x-r) by module]
      simp; ring
  have hr0 : r=0 := by
    apply center_unique S r hz (fun x hx => dot_bound hx.1) ?_ hcent
    intro x hx
    refine ⟨?_,?_⟩
    · change F (-x) ≤ 1
      rw [F_neg]
      exact hx.1
    · change dot (-x) u = 0
      rw [dot_neg_left,show dot x u = 0 from hx.2,neg_zero]
  obtain ⟨n,hn,hnu,hn3,hn4⟩ := inA_normal u
  obtain ⟨m,hm,hmu,hm1,hm2⟩ := inB_normal u
  have hbn : b n=0 := by simp [b,hn3,hn4]
  have ham : a m=0 := by simp [a,hm1,hm2]
  have han : a n=1 := by rw [dot_self,hbn,add_zero] at hn; exact hn
  have hbm : b m=1 := by rw [dot_self,ham,zero_add] at hm; exact hm
  have hnm : n ∈ K ↔ m ∈ K := by
    apply H
    · simp [hnu,hmu]
    · rw [hrad n hnu,hrad m hmu,hr0,sub_zero,sub_zero,dot_self,dot_self,han,hbn,ham,hbm]
      norm_num
  have h : m ∈ K := by change F m ≤ 1; simp [F,ham,hbm]
  have h' := hnm.mpr h
  change F n ≤ 1 at h'
  norm_num [F,han,hbn] at h'

end
end Larman
