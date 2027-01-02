import Labels
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.BigOperators.Field
open scoped BigOperators
noncomputable section
namespace BL
variable {K : Type*} [DecidableEq K] [Fintype K] [Nonempty K]
def axis (k : Option K) : Option K→ℝ := fun l => if l=k then 1 else 0
lemma label_axis (k : Option K) : ∃ v : Vertex K, label v=axis k := by
  cases k with
  | none =>
    obtain ⟨j⟩ := ‹Nonempty K›
    refine ⟨.old (j,true) true,?_⟩; funext l; cases l <;> simp [label,axis,base,baseline,mode,sign]
  | some k =>
    refine ⟨.a (k,false) 1,?_⟩; funext l; cases l <;> simp [label,axis,base,baseline,mode,capMode,sign,parity,eq_comm] <;> split <;> norm_num
def length (v : Vertex K) : ℝ := Real.sqrt (∑ k : Option K, (label v k)^2)
lemma length_pos (v : Vertex K) : 0<length v := by
  obtain ⟨k,hk⟩ := label_nonzero v
  apply Real.sqrt_pos.2
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨k,Finset.mem_univ _,sq_pos_of_ne_zero hk⟩
lemma length_sq (v : Vertex K) : (length v)^2=∑ k : Option K, (label v k)^2 := by
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)
lemma length_inv (v : Vertex K) : length (inv v)=length v := by
  simp [length,label_antipodal]
def unitLabel (v : Vertex K) (k : Option K) : ℝ := label v k / length v
lemma unit_norm (v : Vertex K) : ∑ k : Option K, (unitLabel v k)^2=1 := by
  simp only [unitLabel,div_pow,←Finset.sum_div,length_sq]
  exact div_self (by rw [←length_sq v]; exact pow_ne_zero _ (length_pos v).ne')
lemma unit_antipodal (v : Vertex K) (k : Option K) : unitLabel (inv v) k = -unitLabel v k := by
  simp [unitLabel,length_inv,label_antipodal,neg_div]
lemma unit_axis (k : Option K) : ∃ v : Vertex K, unitLabel v=axis k := by
  obtain ⟨v,hv⟩ := label_axis k
  have h : length v=1 := by
    rw [length,hv]; simp [axis,Finset.sum_ite_eq']
  exact ⟨v,by funext l; simp [unitLabel,h,hv]⟩
lemma span_unit : Submodule.span ℝ (Set.range (unitLabel : Vertex K→Option K→ℝ))=⊤ := by
  let S := Submodule.span ℝ (Set.range (unitLabel : Vertex K→Option K→ℝ))
  apply top_unique; intro f hf
  have ha (k : Option K) : axis k ∈ S := by
    obtain ⟨v,hv⟩ := unit_axis k; rw [←hv]; exact Submodule.subset_span ⟨v,rfl⟩
  have he : f = ∑ k : Option K, f k • axis k := by
    funext l; simp [axis,Finset.sum_apply,Pi.smul_apply,Finset.sum_ite_eq',eq_comm]
  rw [he]; exact S.sum_mem (fun k _ => S.smul_mem (f k) (ha k))
lemma rank_unit : Module.finrank ℝ (Submodule.span ℝ (Set.range (unitLabel : Vertex K→Option K→ℝ)))=Fintype.card K+1 := by
  rw [span_unit, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_option]
def unitWeight (v w : Vertex K) (a : ℝ) : ℝ := a * length w / length v
def unitMass (v : Vertex K) : ℝ := mass v * (length v)^2
lemma unit_weight_pos {v w : Vertex K} {a : ℝ} (ha : 0<a) : 0<unitWeight v w a :=
  div_pos (mul_pos ha (length_pos w)) (length_pos v)
lemma unit_mass_pos (v : Vertex K) : 0<unitMass v := mul_pos (mass_pos v) (sq_pos_of_pos (length_pos v))
lemma unit_reversible {v w : Vertex K} {a b : ℝ} (h : mass v*a=mass w*b) :
    unitMass v*unitWeight v w a=unitMass w*unitWeight w v b := by
  unfold unitMass unitWeight
  field_simp [ne_of_gt (length_pos v),ne_of_gt (length_pos w)]
  exact h
lemma unit_label_eq (σ : Equiv.Perm (Cap K)) (v : Vertex K) (k : Option K) :
    ((nb σ v).map fun w => unitWeight v w.1 w.2 * unitLabel w.1 k).sum = unitLabel v k := by
  have hn : ∀ w : Vertex K×ℝ, unitWeight v w.1 w.2 * unitLabel w.1 k =
      (length v)⁻¹*(w.2*label w.1 k) := by
    intro w; unfold unitWeight unitLabel
    field_simp [ne_of_gt (length_pos v),ne_of_gt (length_pos w.1)]
  simp_rw [hn]
  rw [List.sum_map_mul_left,show ((nb σ v).map fun w=>w.2*label w.1 k).sum=label v k from label_eq σ v k]
  rw [unitLabel,div_eq_mul_inv,mul_comm]
end BL
