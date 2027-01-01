import Shift
namespace Katona
open MeasureTheory Set
theorem gen_injective r : Function.Injective (gen r) := by
  intro s t h
  have H := congrArg FreeGroup.toWord h
  simpa [gen,FreeGroup.toWord_mk,FreeGroup.reduce_singleton] using H
theorem gen_ne_one r (s : Gen r) : gen r s ≠ 1 := by
  intro h
  have H := congrArg FreeGroup.toWord h
  simp [gen,FreeGroup.toWord_mk,FreeGroup.reduce_singleton,FreeGroup.toWord_one] at H
theorem gen_true r (i : Fin (r+1)) : gen r (i,true) = FreeGroup.of i := rfl
theorem gen_false r (i : Fin (r+1)) : gen r (i,false) = (FreeGroup.of i)⁻¹ := by
  rw [← gen_true r i,gen_inv]
  rfl
noncomputable def standardCoords (r : ℕ) (x : Ω) : G r → Bool :=
  fun h => x ((en r).symm h)
theorem standardCoords_map r : pi.map (standardCoords r) =
    Measure.infinitePi (fun _ : G r => coin) := by
  have he : standardCoords r = MeasurableEquiv.piCongrLeft (fun _ : G r => Bool) (en r) := by
    funext x h
    simp [standardCoords,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]
  rw [he]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : G r => coin) (en r)
theorem standardCoords_action r (g h : G r) (x : Ω) :
    standardCoords r (shift r g x) h = standardCoords r x (g⁻¹*h) := by
  simp [standardCoords,shift_apply]
noncomputable def rightCoords (r : ℕ) (x : Ω) : G r → Bool :=
  fun h => x ((en r).symm h⁻¹)
theorem rightCoords_map r : pi.map (rightCoords r) =
    Measure.infinitePi (fun _ : G r => coin) := by
  have he : rightCoords r = MeasurableEquiv.piCongrLeft (fun _ : G r => Bool)
      ((en r).trans (Equiv.inv (G r))) := by
    funext x h
    let e := (en r).trans (Equiv.inv (G r))
    obtain ⟨a,rfl⟩ := e.surjective h
    change rightCoords r x (e a) = MeasurableEquiv.piCongrLeft (fun _ : G r => Bool) e x (e a)
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    simp [rightCoords,e,Equiv.inv]
  rw [he]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : G r => coin) ((en r).trans (Equiv.inv (G r)))
theorem rightCoords_action r (g h : G r) (x : Ω) :
    rightCoords r (shift r g x) h = rightCoords r x (h*g) := by
  simp [rightCoords,shift_apply,mul_inv_rev]
end Katona
