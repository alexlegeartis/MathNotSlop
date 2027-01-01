import Hull
import Geometry
open Set
namespace Honey
noncomputable section
def physL : Raw →ₗ[ℝ] Raw where
  toFun := physical
  map_add' := physical_add
  map_smul' := by intro r v; apply Prod.ext <;> simp [physical] <;> ring
def physHomeo : Raw ≃ₜ Raw where
  toFun := physical
  invFun v := (2*v.1,v.2/s)
  left_inv v := by
    apply Prod.ext <;> simp [physical,s_pos.ne'] <;> field_simp [s_pos.ne'] <;> ring
  right_inv v := by
    apply Prod.ext <;> simp [physical,s_pos.ne'] <;> field_simp [s_pos.ne'] <;> ring
  continuous_toFun := by unfold physical; fun_prop
  continuous_invFun := by fun_prop
theorem raw_tile_translate (c : Cell) :
    rawTile c = (fun x : Raw => cast (center c)+x) '' {v | hex v.1 v.2} := by
  ext p
  constructor
  · intro hp
    refine ⟨p-cast (center c),?_,by abel⟩
    exact hp
  · rintro ⟨v,hv,rfl⟩
    change hex ((cast (center c)+v).1-(center c).1) ((cast (center c)+v).2-(center c).2)
    simpa [cast] using hv
theorem raw_tile_hull (c : Cell) :
    rawTile c = convexHull ℝ (range (fun i : Fin 6 => cast (vertex c i))) := by
  rw [raw_tile_translate,hex_hull]
  let A := (AffineEquiv.constVAdd ℝ Raw (cast (center c))).toAffineMap
  have E := A.image_convexHull (range (fun i : Fin 6 => cast (offset i)))
  change (fun x : Raw => cast (center c)+x) '' convexHull ℝ (range (fun i => cast (offset i))) =
    convexHull ℝ ((fun x : Raw => cast (center c)+x) '' range (fun i => cast (offset i))) at E
  rw [E,← range_comp]
  congr 1
  funext i
  simp [vertex,cast_add,Function.comp_def]
theorem phys_tile (c : Cell) : physHomeo '' rawTile c=refTile c := by
  rw [raw_tile_hull]
  have E := physL.image_convexHull (range (fun i : Fin 6 => cast (vertex c i)))
  change physical '' convexHull ℝ (range (fun i => cast (vertex c i))) =
    convexHull ℝ (physical '' range (fun i => cast (vertex c i))) at E
  change physical '' convexHull ℝ (range (fun i => cast (vertex c i))) = _
  rw [E,← range_comp]
  rfl
theorem phys_segment (x y : Raw) :
    physHomeo '' segment ℝ x y=segment ℝ (physical x) (physical y) :=
  image_segment ℝ physL.toAffineMap x y
end
end Honey
