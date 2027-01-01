import Forest
import Dot
namespace CompactChain
open scoped BigOperators
noncomputable section

def coef (i:Color) (l:ℕ) (u:Layer l) (x:Point l) : ℝ := amp l*wordSign i u*char u x
lemma wordSign_sq (i:Color) {n:ℕ} (u:Word n) : wordSign i u*wordSign i u=1 := by
  have h:=abs_wordSign i u
  nlinarith [sq_abs (wordSign i u)]
lemma coef_zero (i:Color) (l:ℕ) (u:Layer l) : ∑ x:Point l,coef i l u x=0 := by unfold coef;rw [←Finset.mul_sum,sum_char,mul_zero]
lemma coef_cross (i:Color) (l:ℕ) (u v:Layer l) :
  ∑ x:Point l,coef i l u x*coef i l v x=if u=v then (Fintype.card (Point l):ℝ)*(amp l)^2 else 0 := by
  classical
  have H (x:Point l) : coef i l u x*coef i l v x=(amp l)^2*(wordSign i u*wordSign i v)*(char u x*char v x) := by unfold coef;ring
  simp_rw [H];rw [←Finset.mul_sum,sum_char_mul,card_point]
  split_ifs with h
  · subst v;rw [wordSign_sq,mul_one];unfold d;ring
  · rw [mul_zero]
lemma noise_eval (B:Color→(l:ℕ)→Layer l→Vertex→₀ℝ) (i:Color) (l:ℕ) (x:Point l) (u:Vertex) (h:active i l) :
    noise B i (some ⟨l,x⟩) u=∑ a:Layer l,coef i l a x*B i l a u := by
  simp [noise,h,coef,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]

lemma noise_mean (B:Color→(l:ℕ)→Layer l→Vertex→₀ℝ) (i:Color) (l:ℕ) (u:Vertex) :
    ∑ x:Point l,noise B i (some ⟨l,x⟩) u=0 := by
  classical
  by_cases h:active i l
  · simp_rw [noise_eval B i l _ u h]
    rw [Finset.sum_comm];simp_rw [←Finset.sum_mul,coef_zero,zero_mul];simp
  · simp [noise,h]

lemma noise_moment (B C:Color→(l:ℕ)→Layer l→Vertex→₀ℝ) (i:Color) (l:ℕ) (u v:Vertex) :
    ∑ x:Point l,noise B i (some ⟨l,x⟩) u*noise C i (some ⟨l,x⟩) v =
    if active i l then (Fintype.card (Point l):ℝ)*(amp l)^2*∑ a:Layer l,B i l a u*C i l a v else 0 := by
  classical
  by_cases h:active i l
  · simp_rw [if_pos h,noise_eval B i l _ u h,noise_eval C i l _ v h]
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    -- Move the point sum inside and use scalar orthogonality.
    calc
      _ = ∑ a:Layer l,∑ b:Layer l, ((∑ x:Point l,coef i l a x*coef i l b x)*(B i l a u*C i l b v)) := by
        apply Finset.sum_congr rfl;intro a _;rw [Finset.sum_comm]
        apply Finset.sum_congr rfl;intro b _;rw [Finset.sum_mul]
        apply Finset.sum_congr rfl;intro x _;ring
      _ = ∑ a:Layer l, ((Fintype.card (Point l):ℝ)*(amp l)^2)*(B i l a u*C i l a v) := by
        apply Finset.sum_congr rfl;intro a _;rw [Finset.sum_eq_single a]
        · rw [coef_cross,if_pos rfl]
        · intro b _ hba;rw [coef_cross,if_neg (Ne.symm hba),zero_mul]
        · simp
      _ = _ := by rfl
  · simp [noise,h]

lemma F_mean (i:Color) (l:ℕ) (u:Vertex) :
  ∑ x:Point l,F (i,some ⟨l,x⟩) u=(Fintype.card (Point l):ℝ)*rootVec i u := by
  simp [F,Finsupp.add_apply,Finset.sum_add_distrib,noise_mean,Finset.sum_const,nsmul_eq_mul]
lemma G_mean (i:Color) (l:ℕ) (u:Vertex) :
  ∑ x:Point l,G (i,some ⟨l,x⟩) u=-(Fintype.card (Point l):ℝ)*rootVec i u := by
  simp [G,Finsupp.add_apply,Finsupp.neg_apply,Finset.sum_add_distrib,noise_mean,Finset.sum_const,nsmul_eq_mul]
lemma GF_moment (i:Color) (l:ℕ) (u v:Vertex) :
  ∑ x:Point l,G (i,some ⟨l,x⟩) u*F (i,some ⟨l,x⟩) v=
  -(Fintype.card (Point l):ℝ)*(rootVec i u*rootVec i v)+
    (if active i l then (Fintype.card (Point l):ℝ)*(amp l)^2*∑ a:Layer l,V i l a u*U i l a v else 0) := by
  simp only [F,G,Finsupp.add_apply,Finsupp.neg_apply]
  simp_rw [add_mul,mul_add,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,noise_mean,mul_zero,zero_mul,add_zero,zero_add,noise_moment,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring
end
end CompactChain
