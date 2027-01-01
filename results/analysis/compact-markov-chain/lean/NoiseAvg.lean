import RootAvg
namespace CompactChain
open Finset
open scoped Classical
noncomputable section
def pairPeg (l : ℕ) (u v : Vertex) (g : Bit) (a : Layer l) :=
  peg (vert g l a) u * peg (vert g l a) v

lemma at_parent (i : Color) (l : ℕ) (a : Layer l) (u : Vertex) :
    parentVec i l a u = peg (vert (other i) l a) u := by
  simp [parentVec,Finsupp.single_apply,peg]
lemma at_child (i : Color) (l : ℕ) (a : Layer l) (u : Vertex) :
    childVec i l a u = sign (pol i) * peg (vert (other i) (l+1) (child a (branch i))) u := by
  simp [childVec,Finsupp.single_apply,peg]
lemma cancel_pair (g e : Bit) (b : Block) (r : Rest) (l : ℕ) (a : Layer l) (u v : Vertex) :
    (∑ s : Bit, V (g,e,b,s,r) l a u * U (g,e,b,s,r) l a v) =
    2*(pairPeg l u v (g+1) a - pairPeg (l+1) u v (g+1) (child a b)) := by
  rw [sum_bit]
  simp only [V,U,Finsupp.add_apply,Finsupp.sub_apply,at_parent,at_child,
    pol,other,group,branch,sign_zero,sign_one,pairPeg]
  ring

lemma noise_inner (g : Bit) (b : Block) (l : ℕ) (u v : Vertex) :
    (∑ e : Bit, ∑ s : Bit, ∑ r : Rest, if active (g,e,b,s,r) l then
      ∑ a : Layer l, V (g,e,b,s,r) l a u * U (g,e,b,s,r) l a v else 0) =
    2*(Fintype.card Rest:ℝ) * ( (∑ a : Layer l, pairPeg l u v (g+1) a) -
      ∑ a : Layer l, pairPeg (l+1) u v (g+1) (child a b)) := by
  have H (e:Bit) : (∑ s : Bit, ∑ r : Rest, if active (g,e,b,s,r) l then
      ∑ a : Layer l, V (g,e,b,s,r) l a u * U (g,e,b,s,r) l a v else 0)=
      if e=(l:Bit) then ∑ s : Bit, ∑ r : Rest, ∑ a : Layer l, V (g,e,b,s,r) l a u * U (g,e,b,s,r) l a v else 0 := by
    by_cases h:e=(l:Bit)
    · have h' (s:Bit) (r:Rest) : active (g,e,b,s,r) l := h
      rw [if_pos h]
      simp_rw [if_pos (h' _ _)]
    · have h' (s:Bit) (r:Rest) : ¬active (g,e,b,s,r) l := h
      simp [h,h']
  simp_rw [H]; rw [Finset.sum_ite_eq' _ (l:Bit),if_pos (mem_univ _)]
  rw [Finset.sum_comm]
  simp_rw [show ∀ r : Rest, (∑ s : Bit, ∑ a : Layer l,
      V (g,(l:Bit),b,s,r) l a u * U (g,(l:Bit),b,s,r) l a v) =
      2*((∑ a : Layer l, pairPeg l u v (g+1) a) -
      ∑ a : Layer l, pairPeg (l+1) u v (g+1) (child a b)) by
    intro r
    rw [Finset.sum_comm,← Finset.sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun a _ => cancel_pair _ _ _ _ _ _ _ _]
  rw [sum_const,card_univ,nsmul_eq_mul]
  ring

theorem noise_pair (l : ℕ) (u v : Vertex) :
    (∑ i : Color, if active i l then ∑ a : Layer l, V i l a u * U i l a v else 0) =
    2*(Fintype.card Rest:ℝ)*(if u=v then (if u.2.1=l then 64 else 0) -
      (if u.2.1=l+1 then 1 else 0) else 0) := by
  have H (g : Bit) : (∑ b : Block, ∑ a : Layer l, pairPeg (l+1) u v g (child a b)) =
      ∑ a : Layer (l+1), pairPeg (l+1) u v g a :=
    (sum_snoc (n := 9+l) (pairPeg (l+1) u v g)).symm
  rw [Fintype.sum_prod_type]
  have one (g : Bit) :
      (∑ y : Bit × Block × Bit × Rest, if active (g,y) l then
        ∑ a : Layer l, V (g,y) l a u * U (g,y) l a v else 0) =
      2*(Fintype.card Rest:ℝ) * (64 * (∑ a : Layer l, pairPeg l u v (g+1) a) -
        ∑ a : Layer (l+1), pairPeg (l+1) u v (g+1) a) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (α₁ := Block) (α₂ := Bit × Rest),
      Fintype.sum_prod_type (α₁ := Bit) (α₂ := Rest)]
    rw [Finset.sum_comm]
    simp_rw [noise_inner]
    rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,card_block,nsmul_eq_mul,H]
    norm_num
  simp_rw [one]
  rw [← mul_sum,sum_sub_distrib,← mul_sum]
  have reindex (m : ℕ) : (∑ g : Bit, ∑ a : Layer m, pairPeg m u v (g+1) a) =
      if u=v ∧ u.2.1=m then (1:ℝ) else 0 := by
    exact (Equiv.sum_comp (Equiv.addRight (1:Bit))
      (fun g => ∑ a : Layer m, pairPeg m u v g a)).trans (layer_pair m u v)
  rw [reindex,reindex]
  by_cases e : u=v <;> simp [e] <;> split_ifs <;> ring
end
end CompactChain
