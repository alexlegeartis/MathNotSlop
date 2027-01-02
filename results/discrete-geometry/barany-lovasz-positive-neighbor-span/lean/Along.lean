import PolygonCert
import Mathlib.Tactic.FieldSimp
noncomputable section
namespace BL
variable {m : ℕ} (hm : 2≤m)
lemma along_affine (j : Cap (Fin m)) (p q : P2) (a b : ℝ) (hab : a+b=1) :
    along j (a • p+b • q)=a*along j p+b*along j q := by
  have hb : b=1-a := by linarith
  subst b
  rcases j with ⟨i,s⟩; cases s <;> by_cases h : i.val+1<m <;>
    simp [along,sign,h,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,div_eq_mul_inv] <;> ring
include hm in
lemma height_pos : 0<height m-((m-1:ℕ):ℝ)^2 := by
  have hM : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have h : ((m-1:ℕ):ℝ)≤(m:ℝ) := by exact_mod_cast Nat.sub_le m 1
  have hn := Nat.cast_nonneg (α:=ℝ) (m-1)
  have H := mul_le_mul h h hn hM.le
  unfold height; nlinarith [sq_pos_of_pos hM]
include hm in
lemma along_left (j : Cap (Fin m)) : along j (vertex j) = -1 := by
  rcases j with ⟨i,s⟩; cases s <;> by_cases h : i.val+1<m <;>
    simp [along,vertex,sign,one_smul,neg_one_smul,h,bottom]
  all_goals have hi : i.val=m-1 := by omega
  all_goals have hx : xc i=((m-1:ℕ):ℝ) := by simp [xc,hi]; ring
  all_goals rw [hx]; apply (div_eq_iff (ne_of_gt (height_pos hm))).2; ring
lemma along_right (j : Cap (Fin m)) : along j (vertex (cycle hm j))=1 := by
  rcases j with ⟨i,s⟩; cases s <;> by_cases h : i.val+1<m <;>
    simp [along,vertex,cycle,nxt,sign,one_smul,neg_one_smul,h,bottom,xc]
  all_goals try ring
  all_goals exact ne_of_gt (height_pos hm)
lemma side_sep (j k : Cap (Fin m)) (hk : k≠j) :
    k≠j ∧ (k≠cycle hm j ∨ cycle hm k≠j) := by
  refine ⟨hk,?_⟩; by_cases h : k=cycle hm j
  · right; rw [h]; exact cycle_two_ne hm j
  · exact Or.inl h
lemma level_interior (j k : Cap (Fin m)) (hk : k≠j) (a b:ℝ) (ha : 0<a) (hb : 0<b) (hab : a+b=1) :
    level j (a • vertex k + b • vertex (cycle hm k))<0 := by
  rw [level_affine j _ _ a b hab]
  have L := polygon_support hm j k
  have R := polygon_support hm j (cycle hm k)
  by_cases h : k=cycle hm j
  · have hn : level j (vertex (cycle hm k))<0 := by
      apply lt_of_le_of_ne R.1
      intro eq
      rcases R.2.mp eq with he|he
      · rw [h] at he; exact cycle_two_ne hm j he
      · exact hk ((cycle hm).injective he)
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ha.le L.1) (mul_neg_of_pos_of_neg hb hn)
  · have hn : level j (vertex k)<0 := lt_of_le_of_ne L.1 (by intro eq; exact (L.2.mp eq).elim hk h)
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha hn) (mul_nonpos_of_nonneg_of_nonpos hb.le R.1)
end BL
