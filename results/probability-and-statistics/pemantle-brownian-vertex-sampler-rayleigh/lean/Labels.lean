import Orbit
import Mathlib.Data.ZMod.Basic
namespace Fano
open Finset
def vec : Fin 7 → Fin 3 → ZMod 2 :=
  ![![1,0,0],![0,1,0],![1,1,0],![0,0,1],![1,0,1],![0,1,1],![1,1,1]]
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
lemma vec_ne : ∀ i, vec i ≠ 0 := by decide +kernel
lemma vec_inj : ∀ i j, vec i=vec j → i=j := by decide +kernel
lemma vec_all : ∀ x : Fin 3 → ZMod 2, x ≠ 0 → ∃ i, vec i=x := by decide +kernel
/-- In a binary vector space, three distinct nonzero vectors are independent exactly
when their sum is nonzero: a nonzero binary dependence has support of size 1, 2 or 3. -/
lemma basis_labels : ∀ S : Triple, S∈bases ↔ S.card=3 ∧ (∑ i ∈ S,vec i)≠0 := by
  decide +kernel
end Fano
