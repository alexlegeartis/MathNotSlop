import Perimeter
import Mathlib.Data.Multiset.Filter
open Finset
namespace Edmonds
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
def incidentLengths (v : I→V) (i : I) : Multiset ℝ :=
  (univ.erase i).val.map (fun j=>dist (v i) (v j))
lemma count_incident (v : I→V) (i : I) (r : ℝ) :
    ((incidentLengths v i).count r : ℝ)=∑ j,edgeW v (fun x=>if r=x then 1 else 0) i j := by
  classical
  unfold incidentLengths
  rw [Multiset.count_map]
  change ((Finset.filter (fun a=>r=dist (v i) (v a)) (univ.erase i)).card:ℝ)=_
  rw [Finset.natCast_card_filter]
  rw [←Finset.sum_erase (s:=(univ:Finset I)) (a:=i)
    (f:=fun j=>edgeW v (fun x=>if r=x then 1 else 0) i j) (by simp [edgeW])]
  apply sum_congr rfl
  intro j hj
  simp only [edgeW,if_neg (ne_of_mem_erase hj).symm]
theorem uniform_multiset {v : I→V} (h : VertexUniform v) : ∀ i j,incidentLengths v i=incidentLengths v j := by
  classical
  intro i j
  apply Multiset.ext.mpr
  intro r
  exact_mod_cast ((count_incident v i r).trans ((h (fun x=>if r=x then 1 else 0) i j).trans (count_incident v j r).symm))
end
end Edmonds
