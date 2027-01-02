import Orbit
import Zero
namespace Fano
open Finset
noncomputable def z (i : Pt) : ℂ := if i ∈ line then x else y
lemma pos (i : Pt) : 0 < (z i).im := by
  unfold z; split
  · exact upper.2
  · exact upper.1
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
lemma sizes : ∀ S∈bases, (S.filter fun i => i∈line).card = hits S ∧
    (S.filter fun i => i∉line).card = 3-hits S := by decide +kernel
lemma term (S : Triple) (hs : S∈bases) : ∏ i ∈ S, z i = x^(hits S)*y^(3-hits S) := by
  rw [← prod_filter_mul_prod_filter_not S (fun i => i∈line) z]
  congr 1
  · calc
      _ = ∏ _i ∈ S.filter (fun i => i∈line), x :=
        prod_congr rfl fun i hi => if_pos (mem_filter.mp hi).2
      _ = _ := by rw [prod_const,(sizes S hs).1]
  · calc
      _ = ∏ _i ∈ S.filter (fun i => i∉line), y :=
        prod_congr rfl fun i hi => if_neg (mem_filter.mp hi).2
      _ = _ := by rw [prod_const,(sizes S hs).2]
lemma witness (w : Triple → ℝ) (hw : Invariant w) :
    ∑ S ∈ bases, (w S : ℂ)*(∏ i ∈ S,z i) = 0 := by
  let v := fun k : ℕ => (w root : ℂ)*x^k*y^(3-k)
  have e (S : Triple) (hs : S∈bases) : (w S:ℂ)*(∏ i ∈ S,z i) =
      (if hits S=0 then v 0 else 0)+(if hits S=1 then v 1 else 0)+(if hits S=2 then v 2 else 0) := by
    rw [term S hs,same w hw S hs]
    have h := (rows S hs).2
    have hh : hits S=0 ∨ hits S=1 ∨ hits S=2 := by omega
    rcases hh with h'|h'|h' <;> simp [h',v] <;> ring
  rw [sum_congr rfl e,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter,
    sum_const,sum_const,sum_const]
  have hc := counts
  unfold layer at hc
  rw [hc.1,hc.2.1,hc.2.2.1]
  norm_num [v]
  linear_combination (w root:ℂ)*Fano.zero
end Fano
