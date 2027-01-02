import Along
import Local
noncomputable section
namespace BL
variable {m : ℕ} (hm : 2≤m)
abbrev Space := P2 × ℝ
def inCap (j : Cap (Fin m)) : LocalV→Vertex (Fin m)
  | .v i => outer (cycle hm) j i
  | .a i => .a j i
  | .b i => .b j i
def patch (j : Cap (Fin m)) (t : ℝ) (q : P3) : Space :=
  (((1-q.1)/2) • vertex j + ((1+q.1)/2) • vertex (cycle hm j) + (t*q.2.2) • normal j,q.2.1)
def pos (t : ℝ) : Vertex (Fin m)→Space
  | .old j s => (vertex j,sign s)
  | .a j i => patch hm j t (aring i)
  | .b j i => patch hm j t (bring i)
lemma patch_local (j : Cap (Fin m)) (t : ℝ) (v : LocalV) : pos hm t (inCap hm j v)=patch hm j t (loca v) := by
  cases v with
  | a i => rfl
  | b i => rfl
  | v i => fin_cases i <;> simp [pos,inCap,outer,patch,loca,corner,one_smul,zero_smul,sign]
lemma patch_level (j : Cap (Fin m)) (t : ℝ) (q : P3) : level j (patch hm j t q).1=t*q.2.2 := by
  simp only [patch,level_shift]
  rw [level_affine _ _ _ _ _ (by ring), (polygon_support hm j j).2.mpr (Or.inl rfl),
    (polygon_support hm j (cycle hm j)).2.mpr (Or.inr rfl)]
  ring
lemma patch_along (j : Cap (Fin m)) (t : ℝ) (q : P3) : along j (patch hm j t q).1=q.1 := by
  simp only [patch,along_shift]
  rw [along_affine _ _ _ _ _ (by ring),along_left hm j,along_right hm j]
  ring
lemma aring_reflect (i : Fin 4) : aring (2-i)=((aring i).1,-(aring i).2.1,(aring i).2.2) := by
  fin_cases i <;> norm_num [aring,Fin.sub_def]
lemma bring_reflect (i : Fin 4) : bring (2-i)=((bring i).1,-(bring i).2.1,(bring i).2.2) := by
  fin_cases i <;> norm_num [bring,Fin.sub_def]
lemma patch_opp (j : Cap (Fin m)) (t : ℝ) (q : P3) :
    patch hm (opp j) t (q.1,-q.2.1,q.2.2) = -patch hm j t q := by
  simp [patch,cycle_opp hm,vertex_opp,normal_opp,smul_neg,neg_add] <;> ac_rfl
lemma pos_inv (t : ℝ) (v : Vertex (Fin m)) : pos hm t (inv v)= -pos hm t v := by
  cases v with
  | old j s => simp [pos,inv,vertex_opp,sign_neg,Prod.neg_mk]
  | a j i => simp only [inv,pos,aring_reflect]; exact patch_opp hm j t _
  | b j i => simp only [inv,pos,bring_reflect]; exact patch_opp hm j t _
lemma ring_inside_x (i : Fin 4) : |(aring i).1|<1 ∧ |(bring i).1|<1 := by
  fin_cases i <;> norm_num [aring,bring]
lemma ring_inside_y (i : Fin 4) : |(aring i).2.1|<1 ∧ |(bring i).2.1|<1 := by
  fin_cases i <;> norm_num [aring,bring]
lemma level_outside_zero (j : Cap (Fin m)) (w : Vertex (Fin m)) (hw : w∉Set.range (inCap hm j)) :
    level j (pos hm 0 w).1<0 := by
  cases w with
  | old k s =>
    have h1 : k≠j := by
      intro h; subst k; cases s
      · exact hw ⟨.v 3,by simp [inCap,outer,Matrix.cons_val_three]⟩
      · exact hw ⟨.v 0,rfl⟩
    have h2 : k≠cycle hm j := by
      intro h; subst k; cases s
      · exact hw ⟨.v 2,by simp [inCap,outer,Matrix.cons_val_two]⟩
      · exact hw ⟨.v 1,rfl⟩
    exact lt_of_le_of_ne (polygon_support hm j k).1 (by intro h; exact (polygon_support hm j k).2.mp h |>.elim h1 h2)
  | a k i =>
    have hk : k≠j := by intro h; subst k; exact hw ⟨.a i,rfl⟩
    have hx := (abs_lt.mp (ring_inside_x i).1)
    simp only [pos,patch,zero_mul,zero_smul,add_zero]
    exact level_interior hm j k hk _ _ (by linarith) (by linarith) (by ring)
  | b k i =>
    have hk : k≠j := by intro h; subst k; exact hw ⟨.b i,rfl⟩
    have hx := (abs_lt.mp (ring_inside_x i).2)
    simp only [pos,patch,zero_mul,zero_smul,add_zero]
    exact level_interior hm j k hk _ _ (by linarith) (by linarith) (by ring)
end BL
