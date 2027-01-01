import Edges
import Correlation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
namespace CompactChain
open scoped BigOperators
noncomputable section

lemma bdot_comm (x y:Block) : bdot x y=bdot y x := by unfold bdot; apply Finset.sum_congr rfl;intro j _;ring
lemma wordChar_comm {n:ℕ} (u x:Word n) : wordChar u x=wordChar x u := by unfold wordChar;apply Finset.prod_congr rfl;intro j _;rw [bdot_comm]
lemma char_mul_term {n:ℕ} (u:Word n) (x y:Word n×Bit) :
    char u x*char u y=(sign x.2*sign y.2)*wordChar (x.1+y.1) u := by
  unfold char
  calc
    _ = (sign x.2*sign y.2)*(wordChar x.1 u*wordChar y.1 u) := by rw [wordChar_comm u x.1,wordChar_comm u y.1];ring
    _ = _ := by rw [wordChar_add]

lemma corr_same (i j:Color) (l:ℕ) (x y:Point l) (h:¬(parity i=parity j ∧ branch i=branch j ∧ pol i=pol j)) :
    |∑ u:Layer l,wordSign i u*wordSign j u*char u x*char u y| ≤ d l/8^(3+l/3) := by
  have H (u:Layer l) : wordSign i u*wordSign j u*char u x*char u y=(sign x.2*sign y.2)*(wordSign i u*wordSign j u*wordChar (x.1+y.1) u) := by
    linear_combination (wordSign i u*wordSign j u)*char_mul_term u x y
  simp_rw [H];rw [←Finset.mul_sum,abs_mul,abs_mul,abs_sign,abs_sign,one_mul,one_mul]
  exact correlation i j l (x.1+y.1) h

lemma char_child (l:ℕ) (u:Layer l) (b:Block) (y:Point (l+1)) :
    char (child u b) y=(sign y.2*sign (bdot b (y.1 (Fin.last (9+l)))))*wordChar u (Fin.init y.1) := by
  have H : y.1=Fin.snoc (Fin.init y.1) (y.1 (Fin.last (9+l))) := (Fin.snoc_init_self _).symm
  unfold char child; rw [H,bdot_snoc];simp [Fin.init_snoc];ring
lemma corr_up (i j:Color) (l:ℕ) (x:Point l) (y:Point (l+1)) (h:¬(parity i=parity j ∧ branch i=branch j ∧ pol i=pol j)) :
    |∑ u:Layer l,wordSign i u*wordSign j (child u (branch i))*char u x*char (child u (branch i)) y| ≤ d l/8^(3+l/3) := by
  let c := sign (BlockSign.quad (typeCode j (9+l)) (branch i))*sign x.2*sign y.2*sign (bdot (branch i) (y.1 (Fin.last (9+l))))
  have H (u:Layer l) : wordSign i u*wordSign j (child u (branch i))*char u x*char (child u (branch i)) y =
      c*(wordSign i u*wordSign j u*wordChar (x.1+Fin.init y.1) u) := by
    rw [show child u (branch i)=Fin.snoc u (branch i) by rfl,wordSign_snoc]
    rw [show Fin.snoc u (branch i)=child u (branch i) by rfl,char_child,char,wordChar_comm u x.1,wordChar_comm u (Fin.init y.1),← wordChar_add]
    unfold c
    simp only [show Nat.add 9 l = 9+l by rfl]
    ring
  simp_rw [H];rw [←Finset.mul_sum,abs_mul];have hc:|c|=1:=by simp [c,abs_mul,abs_sign]
  rw [hc,one_mul];exact correlation i j l (x.1+Fin.init y.1) h

lemma q_next (l:ℕ) : q l≤2*q (l+1) := by
  have h : (l+1)/3=l/3 ∨ (l+1)/3=l/3+1 := by omega
  rcases h with h|h
  · unfold q;rw [h]; have hp:=qpos l; unfold q at hp; linarith
  · unfold q;rw [h,pow_succ];field_simp <;> norm_num
lemma amp_nonneg (l:ℕ) : 0≤amp l := Real.sqrt_nonneg _
lemma amp_next (l:ℕ) : amp (l+1)≤amp l := by
  unfold amp
  apply Real.sqrt_le_sqrt
  rw [div_le_div_iff₀ (qpos _) (qpos _)]
  have hq:=q_next l
  have hl:=lam_succ l
  have h₁:=mul_le_mul_of_nonneg_left hq (lampos (l+1)).le
  have h₂:=mul_nonneg (lampos (l+1)).le (qpos (l+1)).le
  rw [←hl]
  nlinarith

def rate (l:ℕ) : ℝ := (1/4:ℝ)^(l/3)
lemma rate_nonneg (l:ℕ) : 0≤rate l := by unfold rate;positivity
lemma rate_le_one (l:ℕ) : rate l≤1 := by unfold rate; exact pow_le_one₀ (by norm_num) (by norm_num)
lemma normalized (l:ℕ) : 2*(amp l)^2*(d l/8^(3+l/3))=(3/64:ℝ)*rate l := by
  rw [amp,Real.sq_sqrt (div_nonneg (lampos l).le (qpos l).le)]
  unfold lam q rate
  rw [pow_add,show (8:ℝ)^3=512 by norm_num,show (8:ℝ)^(l/3)=(2:ℝ)^(l/3)*(4:ℝ)^(l/3) by rw [←mul_pow];norm_num,div_pow,one_pow]
  have hd := (dpos l).ne'
  field_simp
  ring
lemma amp0_small : 2*amp 0<1/2 := by
  have h:=amp_sq 0
  have hn:=amp_nonneg 0
  have H : (amp 0)^2=12/(64:ℝ)^9 := by norm_num [q,lam,d] at h; linarith
  nlinarith [sq_nonneg (amp 0-1/4)]

lemma bound_noise_same (i j:Color) (l:ℕ) (x y:Point l) (h:group i=group j)
  (ht:¬(parity i=parity j ∧ branch i=branch j ∧ pol i=pol j)) :
  |dot (noise U i (some ⟨l,x⟩)) (noise V j (some ⟨l,y⟩))|≤(3/64:ℝ)*rate l := by
  by_cases hi:active i l <;> by_cases hj:active j l
  · rw [dot_noise_same _ _ _ _ _ h hi hj,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
    have hb : |1-(if branch i=branch j then sign (pol i)*sign (pol j) else 0)|≤2 := by
      by_cases he:branch i=branch j
      · rw [if_pos he]; apply (abs_sub _ _).trans;rw [abs_one,abs_mul,abs_sign,abs_sign];norm_num
      · simp [he]
    have hc:=corr_same i j l x y ht
    rw [←normalized l]
    have hA : amp l^2*|1-(if branch i=branch j then sign (pol i)*sign (pol j) else 0)| ≤ 2*amp l^2 := by
      simpa only [mul_comm (amp l^2) 2] using mul_le_mul_of_nonneg_left hb (sq_nonneg (amp l))
    exact mul_le_mul hA hc (abs_nonneg _) (by positivity)
  all_goals simp [noise,hi,hj]; exact rate_nonneg l
lemma bound_noise_up (i j:Color) (l:ℕ) (x:Point l) (y:Point (l+1)) (h:group i=group j)
  (ht:¬(parity i=parity j ∧ branch i=branch j ∧ pol i=pol j)) :
  |dot (noise U i (some ⟨l,x⟩)) (noise V j (some ⟨l+1,y⟩))|≤(3/64:ℝ)*rate l := by
  by_cases hi:active i l <;> by_cases hj:active j (l+1)
  · rw [dot_noise_up _ _ _ _ _ h hi hj,abs_mul,abs_mul,abs_sign,mul_one,abs_mul,abs_of_nonneg (amp_nonneg l),abs_of_nonneg (amp_nonneg (l+1)),←normalized l]
    have h₁ : amp l * amp (l+1) ≤ 2*(amp l)^2 := by nlinarith [mul_le_mul_of_nonneg_left (amp_next l) (amp_nonneg l),sq_nonneg (amp l)]
    exact mul_le_mul h₁ (corr_up i j l x y ht) (abs_nonneg _) (by positivity)
  all_goals simp [noise,hi,hj]; exact rate_nonneg l
end
end CompactChain

namespace CompactChain
open scoped BigOperators
noncomputable section
lemma bound_noise_down (i j:Color) (l:ℕ) (x:Point (l+1)) (y:Point l) (h:group i=group j)
  (ht:¬(parity i=parity j ∧ branch i=branch j ∧ pol i=pol j)) :
  |dot (noise U i (some ⟨l+1,x⟩)) (noise V j (some ⟨l,y⟩))|≤(3/64:ℝ)*rate l := by
  by_cases hi:active i (l+1) <;> by_cases hj:active j l
  · rw [dot_noise_down _ _ _ _ _ h hi hj,abs_mul,abs_neg,abs_mul,abs_sign,mul_one,abs_mul,abs_of_nonneg (amp_nonneg _),abs_of_nonneg (amp_nonneg _),←normalized l]
    have he : (∑ v:Layer l,wordSign i (child v (branch j))*wordSign j v*char (child v (branch j)) x*char v y)=
        ∑ v:Layer l,wordSign j v*wordSign i (child v (branch j))*char v y*char (child v (branch j)) x := by
      apply Finset.sum_congr rfl;intro v _;ring
    rw [he]
    have ht' : ¬(parity j=parity i ∧ branch j=branch i ∧ pol j=pol i) := fun h=>ht ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩
    have h₁ : amp (l+1)*amp l ≤ 2*(amp l)^2 := by nlinarith [mul_le_mul_of_nonneg_right (amp_next l) (amp_nonneg l),sq_nonneg (amp l)]
    exact mul_le_mul h₁ (corr_up j i l y x ht') (abs_nonneg _) (by positivity)
  all_goals simp [noise,hi,hj]; exact rate_nonneg l

lemma rate_mono {l k:ℕ} (h:l≤k) : rate k≤rate l := by
  unfold rate
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.div_le_div_right h)

lemma noise_type_zero (i j:Color) (s t:Option Data) (hg:group i=group j)
    (ht:parity i=parity j ∧ branch i=branch j ∧ pol i=pol j) : dot (noise U i s) (noise V j t)=0 := by
  rcases s with _|⟨l,x⟩ <;> rcases t with _|⟨k,y⟩ <;> try solve | simp [noise]
  by_cases hi:active i l <;> by_cases hj:active j k <;> try solve | simp [noise,hi,hj]
  have he : (l:Bit)=(k:Bit) := hi.symm.trans (ht.1.trans hj)
  by_cases e:l=k
  · subst k; rw [dot_noise_same _ _ _ _ _ hg hi hj,if_pos ht.2.1,ht.2.2,sign_sq,sub_self,mul_zero,zero_mul]
  · have h₁ : l+1≠k := by
      intro h; rw [←h,Nat.cast_succ] at he
      have H : (0:Bit)=1 := add_left_cancel (by simpa using he : (l:Bit)+0=(l:Bit)+1)
      exact (by decide : (0:Bit)≠1) H
    have h₂ : l≠k+1 := by
      intro h;rw [h,Nat.cast_succ] at he
      have H : (1:Bit)=0 := add_left_cancel (by simpa using he : (k:Bit)+1=(k:Bit)+0)
      exact (by decide : (1:Bit)≠0) H
    exact dot_noise_far _ _ _ _ _ _ e h₁ h₂

lemma noise_bound_lk (i j:Color) (l k:ℕ) (x:Point l) (y:Point k) :
    |dot (noise U i (some ⟨l,x⟩)) (noise V j (some ⟨k,y⟩))|≤(3/64:ℝ)*rate (min l k) := by
  by_cases hg:group i=group j
  · by_cases ht:parity i=parity j ∧ branch i=branch j ∧ pol i=pol j
    · rw [noise_type_zero _ _ _ _ hg ht,abs_zero];exact mul_nonneg (by norm_num) (rate_nonneg _)
    by_cases e:l=k
    · subst k;simpa using bound_noise_same i j l x y hg ht
    by_cases e₁:l+1=k
    · subst k;simpa [Nat.min_eq_left (show l≤l+1 by omega)] using bound_noise_up i j l x y hg ht
    by_cases e₂:l=k+1
    · subst l;simpa [Nat.min_eq_right (show k≤k+1 by omega)] using bound_noise_down i j k x y hg ht
    rw [dot_noise_far _ _ _ _ _ _ e e₁ e₂,abs_zero];exact mul_nonneg (by norm_num) (rate_nonneg _)
  · rw [dot_noise_group _ _ _ _ _ _ hg,abs_zero];exact mul_nonneg (by norm_num) (rate_nonneg _)

lemma noise_bound (i j:Color) (s t:Option Data) : |dot (noise U i s) (noise V j t)| ≤ (3/64:ℝ) := by
  rcases s with _|⟨l,x⟩ <;> rcases t with _|⟨k,y⟩ <;> try solve | norm_num [noise]
  exact (noise_bound_lk i j l k x y).trans (by have := rate_le_one (min l k);linarith)
end
end CompactChain
