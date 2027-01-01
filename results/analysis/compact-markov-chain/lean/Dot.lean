import Core
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.SMul
namespace CompactChain
open scoped BigOperators
noncomputable section
variable {X:Type*}
lemma dot_single_left (u:X) (a:ℝ) (g:X→₀ℝ) : dot (Finsupp.single u a) g=a*g u := by
  change (Finsupp.single u a).sum (fun i b=>b*g i)=_
  rw [Finsupp.sum_single_index];simp
lemma dot_single_right (f:X→₀ℝ) (u:X) (a:ℝ) : dot f (Finsupp.single u a)=a*f u := by rw [dot_swap,dot_single_left]
lemma dot_add_right (f g h:X→₀ℝ) : dot f (g+h)=dot f g+dot f h := by
  simp [dot,Finsupp.add_apply,mul_add,Finset.sum_add_distrib]
lemma dot_add_left (f g h:X→₀ℝ) : dot (f+g) h=dot f h+dot g h := by
  rw [dot_swap,dot_add_right,dot_swap h f,dot_swap h g]
lemma dot_smul_right (f g:X→₀ℝ) (c:ℝ) : dot f (c•g)=c*dot f g := by
  unfold dot;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro u _;simp [Finsupp.smul_apply,smul_eq_mul];ring
lemma dot_smul_left (f g:X→₀ℝ) (c:ℝ) : dot (c•f) g=c*dot f g := by rw [dot_swap,dot_smul_right,dot_swap g f]
@[simp] lemma dot_zero_right (f:X→₀ℝ) : dot f 0=0 := by simp [dot]
@[simp] lemma dot_zero_left (f:X→₀ℝ) : dot 0 f=0 := by rw [dot_swap,dot_zero_right]
lemma dot_neg_right (f g:X→₀ℝ) : dot f (-g)= -dot f g := by
  rw [show -g=(-1:ℝ)•g by simp,dot_smul_right];ring
lemma dot_neg_left (f g:X→₀ℝ) : dot (-f) g= -dot f g := by rw [dot_swap,dot_neg_right,dot_swap g f]
lemma dot_sub_right (f g h:X→₀ℝ) : dot f (g-h)=dot f g-dot f h := by rw [sub_eq_add_neg,dot_add_right,dot_neg_right,sub_eq_add_neg]
lemma dot_sub_left (f g h:X→₀ℝ) : dot (f-g) h=dot f h-dot g h := by rw [dot_swap,dot_sub_right,dot_swap h f,dot_swap h g]
lemma dot_sum_right {I:Type*} (f:X→₀ℝ) (s:Finset I) (a:I→X→₀ℝ) : dot f (∑ i∈s,a i)=∑ i∈s,dot f (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | insert i s hi ih=>rw [Finset.sum_insert hi,dot_add_right,ih,Finset.sum_insert hi]
lemma dot_sum_left {I:Type*} (f:X→₀ℝ) (s:Finset I) (a:I→X→₀ℝ) : dot (∑ i∈s,a i) f=∑ i∈s,dot (a i) f := by
  rw [dot_swap,dot_sum_right];apply Finset.sum_congr rfl;intro i _;exact dot_swap _ _
lemma dot_single_single [DecidableEq X] (u v:X) (a b:ℝ) : dot (Finsupp.single u a) (Finsupp.single v b) = if u=v then a*b else 0 := by
  classical
  rw [dot_single_left,Finsupp.single_apply];by_cases h:u=v <;> simp [h,eq_comm]
end
end CompactChain
