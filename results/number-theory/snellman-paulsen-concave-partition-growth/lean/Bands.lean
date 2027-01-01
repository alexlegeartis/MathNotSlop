import Mass
import Dyad
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
open scoped BigOperators
namespace SP
noncomputable section

def K (n : ℕ) : ℤ := (Nat.log 2 n+1:ℕ)
def keys (n : ℕ) : Finset ℤ := Finset.Icc (-K n) (K n)
def slice (S : Finset V) (k : ℤ) := S.filter (fun v=>dyad v=k)
lemma slice_sub (S : Finset V) (k : ℤ) : slice S k⊆S := Finset.filter_subset _ _
lemma slice_mem {S : Finset V} {v : V} {k : ℤ} :
    v∈slice S k ↔ v∈S ∧ dyad v=k := Finset.mem_filter
lemma slice_valid {S : Finset V} (h : Valid S) (k : ℤ) : Valid (slice S k) :=
  valid_subset h (slice_sub _ _)
lemma band_mul {S : Finset V} (h : Valid S) (k : ℤ) :
    2*(sumA (slice S k)*sumB (slice S k)) ≤ 3*cost2 (slice S k) := by
  let T := slice S k
  have H (v : V) (hv : v∈T) (w : V) (hw : w∈T) :
      v.1*w.2+w.1*v.2 ≤ 3*min (v.1*w.2) (w.1*v.2) := by
    have hv' := slice_mem.mp hv; have hw' := slice_mem.mp hw
    have hh := dyad_pair (h.1 v hv'.1) (h.1 w hw'.1) (hv'.2.trans hw'.2.symm)
    omega
  have eq1 : sumA T*sumB T=∑ v∈T,∑ w∈T,v.1*w.2 := by
    unfold sumA sumB
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have eq2 : (∑ v∈T,∑ w∈T,w.1*v.2)=sumA T*sumB T := Finset.sum_comm.trans eq1.symm
  have hh : (∑ v∈T,∑ w∈T,(v.1*w.2+w.1*v.2)) ≤ ∑ v∈T,∑ w∈T,3*min (v.1*w.2) (w.1*v.2) :=
    Finset.sum_le_sum (fun v hv=>Finset.sum_le_sum (fun w hw=>H v hv w hw))
  simp_rw [Finset.sum_add_distrib] at hh
  rw [← eq1,eq2] at hh
  simp_rw [← Finset.mul_sum] at hh
  rw [← two_mul] at hh
  exact hh

lemma slice_cost_le (S : Finset V) (J : Finset ℤ) :
    (∑ k∈J,cost2 (slice S k)) ≤ cost2 S := by
  classical
  let P (k : ℤ) := (slice S k).product (slice S k)
  let U := J.biUnion P
  have hdis : ∀ i∈J,∀ j∈J,i≠j→ Disjoint (P i) (P j) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    have h1 := slice_mem.mp (Finset.mem_product.mp hxi).1
    have h2 := slice_mem.mp (Finset.mem_product.mp hxj).1
    exact hij (h1.2.symm.trans h2.2)
  have hsub : U⊆S.product S := by
    intro x hx
    obtain ⟨k,hk,hxk⟩ := Finset.mem_biUnion.mp hx
    have hh := Finset.mem_product.mp hxk
    exact Finset.mem_product.mpr ⟨slice_sub S k hh.1,slice_sub S k hh.2⟩
  let f := fun x : V×V=>min (x.1.1*x.2.2) (x.2.1*x.1.2)
  calc
    _ = ∑ x∈U,f x := by
      unfold U
      rw [Finset.sum_biUnion (fun i hi j hj hij=>hdis i hi j hj hij)]
      apply Finset.sum_congr rfl
      intro k hk
      unfold P cost2
      exact (Finset.sum_product (slice S k) (slice S k) f).symm
    _ ≤ ∑ x∈S.product S,f x := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>Nat.zero_le _)
    _ = _ := by unfold cost2; exact Finset.sum_product S S f

lemma band_cost {S : Finset V} (h : Valid S) (J : Finset ℤ) :
    (∑ k∈J,sumA (slice S k)*sumB (slice S k)) ≤ 3*mass S := by
  have H := Finset.sum_le_sum (s:=J) (fun k _=>band_mul h k)
  simp_rw [← Finset.mul_sum] at H
  have H2 := Nat.mul_le_mul_left 3 (slice_cost_le S J)
  have H3 := Nat.mul_le_mul_left 3 (cost2_le h)
  omega

lemma sumA_slice_le (S : Finset V) (k : ℤ) : sumA (slice S k)≤ sumA S :=
  Finset.sum_le_sum_of_subset_of_nonneg (slice_sub S k) (fun _ _ _=>Nat.zero_le _)
lemma sumB_slice_le (S : Finset V) (k : ℤ) : sumB (slice S k)≤ sumB S :=
  Finset.sum_le_sum_of_subset_of_nonneg (slice_sub S k) (fun _ _ _=>Nat.zero_le _)
lemma all_keys {S : Finset V} (h : Valid S) {n : ℕ} (hm : mass S=n) {v : V} (hv : v∈S) :
    dyad v∈keys n := by
  have hh := coords_le_mass h hv
  rw [hm] at hh
  exact dyad_mem (h.1 v hv) n hh.1 hh.2
lemma slices_inj {S T : Finset V} (hS : Valid S) (hT : Valid T) {n : ℕ}
    (hmS : mass S=n) (hmT : mass T=n)
    (h : ∀ k∈keys n,slice S k=slice T k) : S=T := by
  ext v
  constructor
  · intro hv
    have hk := all_keys hS hmS hv
    have ht : v∈slice S (dyad v) := slice_mem.mpr ⟨hv,rfl⟩
    rw [h _ hk] at ht
    exact (slice_mem.mp ht).1
  · intro hv
    have hk := all_keys hT hmT hv
    have ht : v∈slice T (dyad v) := slice_mem.mpr ⟨hv,rfl⟩
    rw [← h _ hk] at ht
    exact (slice_mem.mp ht).1

end
end SP
