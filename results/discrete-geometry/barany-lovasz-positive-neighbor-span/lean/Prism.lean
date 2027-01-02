import Rank
namespace Prism
noncomputable section
def C : Fin 12 → ℤ := ![2,1,-1,-2,-1,1,2,1,-1,-2,-1,1]
def S : Fin 12 → ℤ := ![0,1,1,0,-1,-1,0,1,1,0,-1,-1]
def U : Fin 12 → ℤ := ![1,0,-1,0,1,0,-1,0,1,0,-1,0]
def V : Fin 12 → ℤ := ![0,1,0,-1,0,1,0,-1,0,1,0,-1]
set_option maxHeartbeats 1200000 in
lemma tables : ∀ i : Fin 12,
   C (i-1)+C (i+1)=C i ∧ S (i-1)+S (i+1)=S i ∧
   U (i-1)+U (i+1)=0 ∧ V (i-1)+V (i+1)=0 ∧
   C (i+6)=C i ∧ S (i+6)=S i ∧ U (i+6)= -U i ∧ V (i+6)= -V i ∧
   C i ^ 2 + 3 * S i ^ 2 = 4 ∧ U i ^ 2 + V i ^ 2 = 1 := by decide
def p (i : Fin 12) (s : Bool) : Fin 4 → ℝ :=
  ![BL.sign s * C i / 2, BL.sign s * S i * Real.sqrt 3 / 2, U i, V i]
lemma eqn (i : Fin 12) (s : Bool) (j : Fin 4) :
    p i s j = 2*p (i-1) s j + 2*p (i+1) s j + p i (!s) j := by
  obtain ⟨c,d,u,v,_⟩ := tables i
  have c' : (C (i-1):ℝ)+C (i+1)=C i := by exact_mod_cast c
  have d' : (S (i-1):ℝ)+S (i+1)=S i := by exact_mod_cast d
  have u' : (U (i-1):ℝ)+U (i+1)=0 := by exact_mod_cast u
  have v' : (V (i-1):ℝ)+V (i+1)=0 := by exact_mod_cast v
  fin_cases j <;> simp [p, BL.sign_neg] <;>
    simp only [← c',← d',show (U (i-1):ℝ) = -U (i+1) by linarith,show (V (i-1):ℝ) = -V (i+1) by linarith] <;> ring
lemma anti (i : Fin 12) (s : Bool) : p (i+6) (!s) = -p i s := by
  obtain ⟨_,_,_,_,c,d,u,v,_⟩ := tables i
  funext j
  fin_cases j <;> simp [p,BL.sign_neg,c,d,u,v] <;> ring
lemma norm2 (i : Fin 12) (s : Bool) : ∑ j : Fin 4, (p i s j)^2=2 := by
  obtain ⟨_,_,_,_,_,_,_,_,h1,h2⟩ := tables i
  have he1 : (C i:ℝ)^2+3*(S i:ℝ)^2=4 := by exact_mod_cast h1
  have he2 : (U i:ℝ)^2+(V i:ℝ)^2=1 := by exact_mod_cast h2
  have hs : (Real.sqrt 3)^2=(3:ℝ) := Real.sq_sqrt (by norm_num)
  rw [Fin.sum_univ_four]
  cases s <;> simp [p,BL.sign,Matrix.cons_val_two,Matrix.cons_val_three] <;> nlinarith [congrArg (fun x : ℝ => (S i:ℝ)^2*x) hs]
lemma span : Submodule.span ℝ (Set.range (fun z : Fin 12 × Bool => p z.1 z.2)) = ⊤ := by
  let W := Submodule.span ℝ (Set.range (fun z : Fin 12 × Bool => p z.1 z.2))
  have m (i : Fin 12) (s : Bool) : p i s ∈ W := Submodule.subset_span ⟨(i,s),rfl⟩
  apply top_unique
  intro x _
  have h := W.add_mem (W.add_mem
    (W.smul_mem ((x 0 - x 1 / Real.sqrt 3)/2) (W.sub_mem (m 0 true) (m 0 false)))
    (W.smul_mem (x 1 / Real.sqrt 3) (W.sub_mem (m 1 true) (m 1 false))))
    (W.add_mem (W.smul_mem (x 2 / 2) (W.add_mem (m 0 true) (m 0 false)))
      (W.smul_mem (x 3 / 2) (W.add_mem (m 1 true) (m 1 false))))
  convert h using 1
  funext j
  have hn : Real.sqrt 3 ≠ 0 := by positivity
  fin_cases j <;> norm_num [p, BL.sign,C,S,U,V] <;> field_simp <;> ring <;> rfl
end
end Prism
