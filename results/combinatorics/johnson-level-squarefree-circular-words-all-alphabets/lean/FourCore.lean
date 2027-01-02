import Base
import Mathlib.Data.Fintype.Basic

open List
namespace Johnson

def fourCore : List (Fin 4) := [0,1,2,3,0,2,3,1,0,3,1,2]

theorem four_length : fourCore.length=12 := rfl

theorem four_count : ∀ a : Fin 4,fourCore.count a=3 := by decide

-- Checking all 12 start positions and the six nonzero possible half lengths
-- suffices. Ordinary kernel decide evaluates this tiny finite computation.
theorem four_prefix_check :
    ∀ (i : Fin 12) (h : Fin 7), h.val≠0 →
    (fourCore.rotate i.val).take h.val ≠ ((fourCore.rotate i.val).drop h.val).take h.val := by
  decide

theorem four_csf : CSF fourCore := by
  apply csf_of_prefix_test
  intro i u hu hf
  have hp := hf.length_le
  rw [List.length_append,List.length_rotate,four_length] at hp
  have hm : 0<u.length := List.length_pos_iff.mpr hu
  let j : Fin 12 := ⟨i%12,Nat.mod_lt _ (by decide)⟩
  let h : Fin 7 := ⟨u.length,by omega⟩
  have H := four_prefix_check j h (by dsimp [h]; omega)
  change (fourCore.rotate (i%12)).take u.length ≠
    ((fourCore.rotate (i%12)).drop u.length).take u.length at H
  have er : fourCore.rotate (i%12)=fourCore.rotate i := by
    rw [←four_length,List.rotate_mod]
  rw [er] at H
  obtain ⟨s,hs⟩ := hf
  rw [←hs,List.append_assoc,List.take_left,List.drop_left,List.take_left] at H
  exact H rfl

end Johnson
