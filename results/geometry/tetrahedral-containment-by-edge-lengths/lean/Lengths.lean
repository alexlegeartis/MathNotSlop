module
public import Frame
@[expose] public section
open scoped Matrix BigOperators
open Matrix Finset
namespace TetraGeom

def edgeSq (P : Tet) (i j : Fin 4) : ℝ :=
  dot (P.vertex i-P.vertex j) (P.vertex i-P.vertex j)
noncomputable def gramOf (d : Fin 4→Fin 4→ℝ) : M :=
  fun i j=>(d 0 i.succ+d 0 j.succ-d i.succ j.succ)/2
theorem gramOf_exact (P : Tet) : gramOf (edgeSq P)=P.Bᵀ*P.B := by
  ext i j
  rw [dot_col_mul]
  simp [gramOf,edgeSq,dot_exp,column]
  ring

theorem gram_symm (P : Tet) (i j : Fin 3) : (gramOf (edgeSq P)) i j=(gramOf (edgeSq P)) j i := by
  rw [gramOf_exact,dot_col_mul,dot_col_mul,dot_comm]

noncomputable def ga (G : M) : ℝ := Real.sqrt (G 0 0)
noncomputable def gb (G : M) : ℝ := G 0 1/ga G
noncomputable def gc (G : M) : ℝ := G 0 2/ga G
noncomputable def gd2 (G : M) : ℝ := G 1 1-(gb G)^2
noncomputable def gd (G : M) : ℝ := Real.sqrt (gd2 G)
noncomputable def ge (G : M) : ℝ := (G 1 2-gb G*gc G)/gd G
noncomputable def gf2 (G : M) : ℝ := G 2 2-(gc G)^2-(ge G)^2
noncomputable def gf (G : M) : ℝ := Real.sqrt (gf2 G)

/-- Explicit positive-diagonal Cholesky factor of the edge Gram matrix. -/
noncomputable def chol (G : M) : M := !![ga G,gb G,gc G;0,gd G,ge G;0,0,gf G]

theorem gram00_pos (P : Tet) : 0<gramOf (edgeSq P) 0 0 := by
  rw [gramOf_exact,dot_col_mul]
  exact dot_self_pos (column_ne_zero P 0)

theorem gram_d2_pos (P : Tet) : 0<gd2 (gramOf (edgeSq P)) := by
  let G := gramOf (edgeSq P)
  let u := column P.B 0
  let v := column P.B 1
  let a := ga G
  let w := v-(G 0 1/G 0 0) • u
  have ha0 : 0<G 0 0 := gram00_pos P
  have ha : 0<a := Real.sqrt_pos.mpr ha0
  have hsq : a^2=G 0 0 := Real.sq_sqrt ha0.le
  have h00 : G 0 0=dot u u := by simp [G,u,gramOf_exact,dot_col_mul]
  have h01 : G 0 1=dot u v := by simp [G,u,v,gramOf_exact,dot_col_mul]
  have h11 : G 1 1=dot v v := by simp [G,v,gramOf_exact,dot_col_mul]
  have hw : w≠0 := by
    intro h
    have hh := sub_eq_zero.mp h
    change v=(G 0 1/G 0 0) • u at hh
    have h' := congrArg (fun x=>P.L *ᵥ x) hh
    change P.L *ᵥ column P.B 1 = P.L *ᵥ ((G 0 1/G 0 0) • column P.B 0) at h'
    rw [Matrix.mulVec_smul,←col_mulvec,←col_mulvec,P.LBx,P.LBx] at h'
    have h1 := congrFun h' 1
    simp [basisV] at h1
  have hp := dot_self_pos hw
  have hdot : dot w w=G 1 1-(G 0 1)^2/(G 0 0) := by
    unfold w
    have hsub (x y z : V) : dot (x-y) z=dot x z-dot y z := by rw [dot_comm (x-y),dot_sub,dot_comm z x,dot_comm z y]
    simp only [hsub,dot_sub,dot_smul,dot_smul_left]
    rw [dot_comm v u]
    rw [←h00,←h01,←h11]
    field_simp [ne_of_gt ha0]
    <;> ring
  rw [hdot] at hp
  change 0<G 1 1-(G 0 1/a)^2
  rw [div_pow,hsq]
  exact hp

theorem chol_gram (P : Tet) : (chol (gramOf (edgeSq P)))ᵀ*chol (gramOf (edgeSq P))=gramOf (edgeSq P)
    ∧ 0<(chol (gramOf (edgeSq P))).det := by
  let G := gramOf (edgeSq P)
  let a:=ga G; let b:=gb G; let c:=gc G; let d:=gd G; let e:=ge G; let f:=gf G
  have ha0 : 0<G 0 0 := gram00_pos P
  have ha : 0<a := Real.sqrt_pos.mpr ha0
  have haa : G 0 0=a^2 := (Real.sq_sqrt ha0.le).symm
  have hab : G 0 1=a*b := by
    change _=a*(G 0 1/a)
    rw [mul_div_cancel₀ _ (ne_of_gt ha)]
  have hac : G 0 2=a*c := by
    change _=a*(G 0 2/a)
    rw [mul_div_cancel₀ _ (ne_of_gt ha)]
  have hd0 : 0<gd2 G := gram_d2_pos P
  have hd : 0<d := Real.sqrt_pos.mpr hd0
  have hdd' : d^2=G 1 1-b^2 := Real.sq_sqrt hd0.le
  have hdd : G 1 1=b^2+d^2 := by linarith
  have hde : G 1 2=b*c+d*e := by
    change _=b*c+d*((G 1 2-b*c)/d)
    rw [mul_div_cancel₀ _ (ne_of_gt hd)]
    ring
  have h10 : G 1 0=G 0 1 := gram_symm P 1 0
  have h20 : G 2 0=G 0 2 := gram_symm P 2 0
  have h21 : G 2 1=G 1 2 := gram_symm P 2 1
  have hdet : G.det=a^2*d^2*(G 2 2-c^2-e^2) := by
    rw [Matrix.det_fin_three,h10,h20,h21,haa,hab,hac,hdd,hde]
    ring
  have hgdet : 0<G.det := by
    rw [show G=P.Bᵀ*P.B from gramOf_exact P,Matrix.det_mul,Matrix.det_transpose]
    exact mul_self_pos.mpr P.nonsing
  have hf0 : 0<gf2 G := by
    change 0<G 2 2-c^2-e^2
    rw [hdet] at hgdet
    exact (mul_pos_iff_of_pos_left (mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hd))).mp hgdet
  have hf : 0<f := Real.sqrt_pos.mpr hf0
  have hff' : f^2=G 2 2-c^2-e^2 := Real.sq_sqrt hf0.le
  have hff : G 2 2=c^2+e^2+f^2 := by linarith
  change (chol G)ᵀ*chol G=G ∧ 0<(chol G).det
  have hchol : chol G=!![a,b,c;0,d,e;0,0,f] := rfl
  rw [hchol]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_three,h10,h20,h21,haa,hab,hac,hdd,hde,hff] <;> ring
  · rw [Matrix.det_fin_three]
    simp
    positivity

noncomputable def canonical (P : Tet) : Tet :=
  ⟨chol (gramOf (edgeSq P)),ne_of_gt (chol_gram P).2⟩
theorem canonical_gram (P : Tet) :
    (canonical P).Bᵀ*(canonical P).B=P.Bᵀ*P.B :=
  (chol_gram P).1.trans (gramOf_exact P)

theorem equal_lengths_canonical {P Q : Tet} (h : edgeSq P=edgeSq Q) :
    (canonical P).B=(canonical Q).B := by
  unfold canonical
  simp [h]

#print axioms TetraGeom.chol_gram
#print axioms TetraGeom.equal_lengths_canonical
end TetraGeom
