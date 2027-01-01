import Mathlib.Data.Finsupp.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Ring
namespace CompactChain
open scoped BigOperators
open Finset

noncomputable section

def dot {V:Type*} (f g:V→₀ℝ) : ℝ := ∑ u ∈ f.support, f u * g u

lemma dot_swap {V:Type*} (f g:V→₀ℝ) : dot f g=dot g f := by
  classical
  unfold dot
  calc
    ∑ u∈f.support, f u*g u = ∑ u∈f.support ∪ g.support, f u*g u := by
      apply Finset.sum_subset (Finset.subset_union_left)
      intro i _ hi; rw [Finsupp.notMem_support_iff.mp hi,zero_mul]
    _ = ∑ u∈f.support ∪ g.support, g u*f u := by congr 1; funext; ring
    _ = ∑ u∈g.support, g u*f u := by
      symm; apply Finset.sum_subset (Finset.subset_union_right)
      intro i _ hi; rw [Finsupp.notMem_support_iff.mp hi,zero_mul]

structure Centered {S V:Type*} (w:S→ℝ) (F G:S→V→₀ℝ) : Prop where
  fs : ∀ v, Summable (fun s=>w s* F s v)
  gs : ∀ u, Summable (fun s=>w s* G s u)
  ms : ∀ u v, Summable (fun s=>w s*G s u*F s v)
  fzero : ∀ v, ∑' s,w s* F s v=0
  gzero : ∀ u, ∑' s,w s* G s u=0
  mzero : ∀ u v, ∑' s,w s*G s u*F s v=0

lemma sum_row {S V:Type*} {w:S→ℝ} {F G:S→V→₀ℝ} (H:Centered w F G) (s:S) :
    Summable (fun z=>w z*dot (F s) (G z)) ∧ ∑' z,w z*dot (F s) (G z)=0 := by
  classical
  have eq (z:S) : w z*dot (F s) (G z)= ∑ u∈(F s).support, F s u*(w z*G z u) := by
    rw [dot,Finset.mul_sum]; apply Finset.sum_congr rfl; intro u hu; ring
  have hs (u:V) : Summable (fun z=>F s u*(w z*G z u)) := (H.gs u).mul_left _
  refine ⟨?_,?_⟩
  · simp only [eq]; exact summable_sum (s:=_) (fun u _=>hs u)
  · simp only [eq,Summable.tsum_finsetSum (fun u _=>hs u),tsum_mul_left,H.gzero,mul_zero,Finset.sum_const_zero]

lemma sum_col {S V:Type*} {w:S→ℝ} {F G:S→V→₀ℝ} (H:Centered w F G) (t:S) :
    Summable (fun z=>w z*dot (F z) (G t)) ∧ ∑' z,w z*dot (F z) (G t)=0 := by
  classical
  have eq (z:S) : w z*dot (F z) (G t)= ∑ v∈(G t).support, G t v*(w z*F z v) := by
    rw [dot_swap (F z),dot,Finset.mul_sum]; apply Finset.sum_congr rfl; intro v hv; ring
  have hs (v:V) : Summable (fun z=>G t v*(w z*F z v)) := (H.fs v).mul_left _
  refine ⟨?_,?_⟩
  · simp only [eq]; exact summable_sum (s:=_) (fun v _=>hs v)
  · simp only [eq,Summable.tsum_finsetSum (fun v _=>hs v),tsum_mul_left,H.fzero,mul_zero,Finset.sum_const_zero]

lemma sum_mixed {S V:Type*} {w:S→ℝ} {F G:S→V→₀ℝ} (H:Centered w F G) (s t:S) :
    Summable (fun z=>w z*dot (F s) (G z)*dot (F z) (G t)) ∧
      ∑' z,w z*dot (F s) (G z)*dot (F z) (G t)=0 := by
  classical
  have eq (z:S) : w z*dot (F s) (G z)*dot (F z) (G t)=
      ∑ u∈(F s).support, ∑ v∈(G t).support, (F s u*G t v)*(w z*G z u*F z v) := by
    rw [dot_swap (F z),dot,dot]
    rw [show w z * (∑ u∈(F s).support, F s u*G z u) = (∑ u∈(F s).support, w z*(F s u*G z u)) by rw [Finset.mul_sum], Finset.sum_mul]
    apply Finset.sum_congr rfl; intro u hu; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v hv; ring
  have hs (u v:V) : Summable (fun z=>(F s u*G t v)*(w z*G z u*F z v)) := (H.ms u v).mul_left _
  have hs' (u:V) : Summable (fun z=>∑ v∈(G t).support, (F s u*G t v)*(w z*G z u*F z v)) :=
    summable_sum (s:=_) (fun v _=>hs u v)
  refine ⟨?_,?_⟩
  · simp only [eq]; exact summable_sum (s:=_) (fun u _=>hs' u)
  · simp only [eq,Summable.tsum_finsetSum (fun u _=>hs' u),Summable.tsum_finsetSum (fun v _=>hs _ v),tsum_mul_left,H.mzero,mul_zero,Finset.sum_const_zero]

def density {S V:Type*} (F G:S→V→₀ℝ) (s t:S) : ℝ := 1+dot (F s) (G t)

structure KernelIdentities {S:Type*} (w:S→ℝ) (p:S→S→ℝ) : Prop where
  rowS : ∀ s,Summable (fun z=>w z*p s z)
  colS : ∀ t,Summable (fun z=>w z*p z t)
  twoS : ∀ s t,Summable (fun z=>w z*p s z*p z t)
  row : ∀ s, ∑' z,w z*p s z=1
  col : ∀ t, ∑' z,w z*p z t=1
  two : ∀ s t, ∑' z,w z*p s z*p z t=1

lemma identities {S V:Type*} {w:S→ℝ} {F G:S→V→₀ℝ} (hw:Summable w)
    (h1:∑' z,w z=1) (H:Centered w F G) : KernelIdentities w (density F G) := by
  have roweq (s z:S) : w z*density F G s z=w z+w z*dot (F s) (G z) := by unfold density; ring
  have coleq (z t:S) : w z*density F G z t=w z+w z*dot (F z) (G t) := by unfold density; ring
  have twoeq (s z t:S) : w z*density F G s z*density F G z t =
      (w z+w z*dot (F s) (G z)+w z*dot (F z) (G t))+w z*dot (F s) (G z)*dot (F z) (G t) := by unfold density; ring
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro s; simp only [roweq]; exact hw.add (sum_row H s).1
  · intro t; simp only [coleq]; exact hw.add (sum_col H t).1
  · intro s t; simp only [twoeq]; exact ((hw.add (sum_row H s).1).add (sum_col H t).1).add (sum_mixed H s t).1
  · intro s; simp only [roweq,Summable.tsum_add hw (sum_row H s).1,h1,(sum_row H s).2,add_zero]
  · intro t; simp only [coleq,Summable.tsum_add hw (sum_col H t).1,h1,(sum_col H t).2,add_zero]
  · intro s t; simp only [twoeq,Summable.tsum_add ((hw.add (sum_row H s).1).add (sum_col H t).1) (sum_mixed H s t).1,Summable.tsum_add (hw.add (sum_row H s).1) (sum_col H t).1,Summable.tsum_add hw (sum_row H s).1,h1,(sum_row H s).2,(sum_col H t).2,(sum_mixed H s t).2,add_zero]
end
end CompactChain
