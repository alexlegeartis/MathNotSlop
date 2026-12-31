import Transfer
import FiniteCheck
namespace StrausWilf
theorem motif_bounds {A : Type*} [DecidableEq A] (m:Fin 6→A) (hm:Compatible m) :
    MotifBounds m := by
  apply (bounds_kernel m (code m) (code_kernel m)).mpr
  exact bounded_check (code m) (code_le m) ((compatible_kernel m (code m) (code_kernel m)).mp hm)
#print axioms motif_bounds
end StrausWilf
