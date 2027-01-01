import NewNorm
import Family
open Filter Topology Set NormedSpace
namespace Helson
noncomputable section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] {E : Set ℂ} (M : ShiftModel (Y:=Y) E)
def groupData (hr : Reflexive Y) : GroupData (NewSpace M) where
  U := U M
  zero := U_zero M
  add := U_add M
  L := L M
  Lpos := Lpos M
  upper := U_upper M
  lower := U_lower M
  strict := U_strict M
  ref := new_ref M hr
  weak := U_weak M hr
end
end Helson
