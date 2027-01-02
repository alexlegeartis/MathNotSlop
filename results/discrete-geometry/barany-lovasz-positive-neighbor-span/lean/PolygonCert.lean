import Planar
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.Prod
noncomputable section
namespace BL
variable {m : ℕ} (hm : 2≤m)
include hm in
lemma xcast_sub : ((m-1:ℕ):ℝ) = (m:ℝ)-1 := by
  rw [Nat.cast_sub (show 1≤m by omega),Nat.cast_one]
lemma x_abs_sq (i : Fin m) : (xc i)^2 ≤ (m:ℝ)^2 := by
  have h := xc_bound i
  nlinarith [abs_nonneg (xc i),sq_abs (xc i)]
lemma same_level (i k : Fin m) (h : i.val+1<m) :
    baseLevel i (bottom k)= -((xc k-xc i)*(xc k-xc i-2)) := by
  simp [baseLevel,bottom,h]; ring
lemma same_level_nonpos (i k:Fin m) (h : i.val+1<m) :
    baseLevel i (bottom k)≤0 ∧ (baseLevel i (bottom k)=0 ↔ k.val=i.val ∨ k.val=i.val+1) := by
  rw [same_level i k h]
  have he : xc k-xc i = 2*((k.val:ℝ)-(i.val:ℝ)) := by unfold xc; ring
  rw [he]
  have hl : k.val≤i.val ∨ i.val+1≤k.val := by omega
  constructor
  · rcases hl with hL|hR
    · have h' : (k.val:ℝ)≤(i.val:ℝ) := by exact_mod_cast hL
      exact neg_nonpos.mpr (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
    · have h' : (i.val:ℝ)+1≤(k.val:ℝ) := by exact_mod_cast hR
      exact neg_nonpos.mpr (mul_nonneg (by linarith) (by linarith))
  · rw [neg_eq_zero,mul_eq_zero]; constructor
    · rintro (q|q)
      · left; exact_mod_cast (show (k.val:ℝ)=(i.val:ℝ) by linarith)
      · right; exact_mod_cast (show (k.val:ℝ)=(i.val:ℝ)+1 by linarith)
    · rintro (q|q)
      · left; have q' : (k.val:ℝ)=(i.val:ℝ) := by exact_mod_cast q
        linarith
      · right; have q' : (k.val:ℝ)=(i.val:ℝ)+1 := by exact_mod_cast q
        linarith
lemma opp_level_neg (i k:Fin m) (h : i.val+1<m) : baseLevel i (-bottom k)<0 := by
  have hM : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hI := xc_bound i
  have hK := xc_bound k
  have hJ := xc_bound (⟨i.val+1,h⟩ : Fin m)
  have he : xc (⟨i.val+1,h⟩ : Fin m)=xc i+2 := by simp [xc]; ring
  rw [he] at hJ
  have lower (x y : ℝ) (hx : |x|≤(m:ℝ)) (hy : |y|≤(m:ℝ)) : -(m:ℝ)^2≤x*y := by
    have H := mul_le_mul hx hy (abs_nonneg _) hM.le
    rw [←abs_mul, ←pow_two] at H
    exact (abs_le.mp H).1
  have upper (x y : ℝ) (hx : |x|≤(m:ℝ)) (hy : |y|≤(m:ℝ)) : x*y≤(m:ℝ)^2 := by
    have H := mul_le_mul hx hy (abs_nonneg _) hM.le
    rw [←abs_mul, ←pow_two] at H
    exact (abs_le.mp H).2
  simp [baseLevel,bottom,h,height]
  nlinarith [lower (xc i) (xc i+2) hI hJ,lower (xc i) (xc k) hI hK,
    lower (xc i+2) (xc k) hJ hK,upper (xc k) (xc k) hK hK,sq_pos_of_pos hM]
lemma wrap_same (i k:Fin m) (h : ¬ i.val+1<m) :
    baseLevel i (bottom k)≤0 ∧ (baseLevel i (bottom k)=0 ↔ k=i) := by
  have hi : i.val=m-1 := by omega
  have hk : (k.val:ℝ)≤((m-1:ℕ):ℝ) := by exact_mod_cast (show k.val≤m-1 by omega)
  simp [baseLevel,bottom,h,xc]
  constructor
  · linarith
  · constructor
    · intro he; apply Fin.ext; rw [hi]; exact_mod_cast (show (k.val:ℝ)=((m-1:ℕ):ℝ) by linarith)
    · rintro rfl; rw [hi]; ring
lemma wrap_opp (i k:Fin m) (h : ¬ i.val+1<m) :
    baseLevel i (-bottom k)≤0 ∧ (baseLevel i (-bottom k)=0 ↔ k.val=0) := by
  simp [baseLevel,bottom,h,xc]

lemma polygon_support (j k : Cap (Fin m)) : level j (vertex k)≤0 ∧
    (level j (vertex k)=0 ↔ k=j ∨ k=cycle hm j) := by
  rcases j with ⟨i,s⟩; rcases k with ⟨k,t⟩
  cases s <;> cases t <;> by_cases h : i.val+1<m <;>
    simp [level,vertex,cycle,nxt,sign,h,one_smul,neg_one_smul] <;> try exact ⟨(opp_level_neg i k h).le,by simp [(opp_level_neg i k h).ne]⟩
  all_goals first
    | exact ⟨(same_level_nonpos i k h).1, (same_level_nonpos i k h).2.trans (by simp [Fin.ext_iff])⟩
    | exact wrap_same i k h
    | exact ⟨(wrap_opp i k h).1,(wrap_opp i k h).2.trans (by simp [Fin.ext_iff])⟩
end BL
