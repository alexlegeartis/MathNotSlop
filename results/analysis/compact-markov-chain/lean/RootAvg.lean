import Forest
namespace CompactChain
noncomputable section
open scoped Classical
open Finset
def peg (x u : Vertex) : ℝ := if x=u then 1 else 0
theorem peg_pair (x u v : Vertex) : peg x u * peg x v =
    if u=v then peg x u else 0 := by
  classical
  by_cases h : x=u
  · subst u; simp [peg]
  simp [peg,h]

theorem layer_pair (l : ℕ) (u v : Vertex) :
    (∑ g : Bit, ∑ a : Layer l, peg (vert g l a) u * peg (vert g l a) v) =
    if u=v ∧ u.2.1=l then 1 else 0 := by
  classical
  simp_rw [peg_pair]
  by_cases e : u=v
  · subst v
    rcases u with ⟨k,m,b⟩
    by_cases h : m=l
    · subst m
      simp [peg,vert,ite_and]
    · simp [peg,vert,h,Ne.symm h]
  simp [e]

def RC : (Bit × Layer 0) × Bit ≃ Color where
  toFun p := (p.1.1,(rootEquiv.symm p.1.2).1,(rootEquiv.symm p.1.2).2.1,p.2,
    (rootEquiv.symm p.1.2).2.2)
  invFun i := ((group i,root i),pol i)
  left_inv := by
    rintro ⟨⟨g,a⟩,s⟩
    change ((g,rootEquiv (rootEquiv.symm a)),s) = _
    rw [Equiv.apply_symm_apply]
  right_inv := by
    rintro ⟨g,p,b,s,r⟩
    simp [group,root,parity,branch,rest,pol]

lemma root_at (g : Bit) (a : Layer 0) (s : Bit) (u : Vertex) :
    rootVec (RC ((g,a),s)) u = sign s * peg (vert g 0 a) u := by
  classical
  have he : root (RC ((g,a),s)) = a := rootEquiv.apply_symm_apply a
  rw [rootVec,he,Finsupp.single_apply]
  change (if vert g 0 a = u then sign s else 0) = _
  simp [peg]

lemma root_zero (u : Vertex) : (∑ i : Color, rootVec i u) = 0 := by
  rw [← Equiv.sum_comp RC,Fintype.sum_prod_type]
  apply sum_eq_zero
  rintro ⟨g,a⟩ _
  rw [sum_bit,root_at,root_at,sign_zero,sign_one]
  ring

lemma root_pair (u v : Vertex) :
    (∑ i : Color, rootVec i u * rootVec i v) = if u=v ∧ u.2.1=0 then 2 else 0 := by
  classical
  rw [← Equiv.sum_comp RC,Fintype.sum_prod_type]
  calc
    _ = 2 * ∑ g : Bit, ∑ a : Layer 0, peg (vert g 0 a) u * peg (vert g 0 a) v := by
      rw [Fintype.sum_prod_type,mul_sum]
      apply sum_congr rfl
      intro g _
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      rw [sum_bit,root_at,root_at,root_at,root_at,sign_zero,sign_one]
      ring
    _ = _ := by rw [layer_pair];split <;> norm_num
end
end CompactChain
