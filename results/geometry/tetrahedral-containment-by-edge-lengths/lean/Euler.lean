module
public import Frame
public import Contact
@[expose] public section
open scoped Matrix BigOperators
open Matrix Finset
namespace TetraGeom

theorem col_mul (A B : M) (j : Fin 3) : column (A*B) j=A *ᵥ column B j := rfl
theorem col_unit {A : M} (hA : Ortho A) (j : Fin 3) : dot (column A j) (column A j)=1 := by
  rw [←dot_col_mul,hA]
  simp
theorem col_orth {A : M} (hA : Ortho A) {i j : Fin 3} (hij : i≠j) :
    dot (column A i) (column A j)=0 := by
  rw [←dot_col_mul,hA]
  simp [Matrix.one_apply,hij]
theorem basis_col (A : M) (j : Fin 3) : A *ᵥ basisV j=column A j := col_mulvec A j

/-- A proper rotation fixing the third axis is a plane rotation; use
the first column and the 2-by-2 determinant, no angular branches. -/
theorem fixes_axis_is_Z {N : M} (hN : Proper N) (hfix : column N 2=basisV 2) :
    ∃ c s : ℝ,c^2+s^2=1 ∧ N=Zrot c s := by
  have h02 : N 0 2=0 := by simpa [column,basisV] using congrFun hfix 0
  have h12 : N 1 2=0 := by simpa [column,basisV] using congrFun hfix 1
  have h22 : N 2 2=1 := by simpa [column,basisV] using congrFun hfix 2
  have h20 := col_orth hN.1 (show (2:Fin 3)≠0 by decide)
  have h21 := col_orth hN.1 (show (2:Fin 3)≠1 by decide)
  rw [dot_exp] at h20 h21
  simp [column,h02,h12,h22] at h20 h21
  have hn := col_unit hN.1 0
  rw [dot_exp] at hn
  simp [column,h20] at hn
  have hd := hN.2
  rw [Matrix.det_fin_three] at hd
  simp [h02,h12,h22,h20,h21] at hd
  have ho := col_orth hN.1 (show (0:Fin 3)≠1 by decide)
  rw [dot_exp] at ho
  simp [column,h20,h21] at ho
  have hn' : (N 0 0)^2+(N 1 0)^2=1 := by nlinarith
  have hb : N 0 1= -N 1 0 := by
    calc
      _ = (N 0 0)^2*N 0 1+(N 1 0)^2*N 0 1 := by rw [←add_mul,hn',one_mul]
      _ = N 0 0*(N 0 0*N 0 1+N 1 0*N 1 1)-N 1 0*(N 0 0*N 1 1-N 0 1*N 1 0) := by ring
      _ = _ := by rw [ho,hd]; ring
  have hd' : N 1 1=N 0 0 := by
    calc
      _ = (N 0 0)^2*N 1 1+(N 1 0)^2*N 1 1 := by rw [←add_mul,hn',one_mul]
      _ = N 1 0*(N 0 0*N 0 1+N 1 0*N 1 1)+N 0 0*(N 0 0*N 1 1-N 0 1*N 1 0) := by ring
      _ = _ := by rw [ho,hd]; ring
  refine ⟨N 0 0,N 1 0,by nlinarith,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Zrot,h02,h12,h22,h20,h21,hb,hd']

/-- Decomposition of every proper rotation with lower-right entry zero. -/
theorem equator_euler {M0 : M} (hM : Proper M0) (heq : M0 2 2=0) :
    ∃ c s a b : ℝ,c^2+s^2=1 ∧ a^2+b^2=1 ∧ M0=Zrot c s*Yrot 0 1*Zrot a b := by
  let c := M0 0 2
  let s := M0 1 2
  have hh := col_unit hM.1 2
  rw [dot_exp] at hh
  have hc : c^2+s^2=1 := by simp [column,heq,c,s] at hh ⊢; nlinarith
  let U := Zrot c s*Yrot 0 1
  have hU : Proper U := proper_mul (Zproper hc) (Yproper (by norm_num))
  have hcol : column U 2=column M0 2 := by
    funext i
    fin_cases i <;> simp [column,U,Zrot,Yrot,Matrix.mul_apply,Fin.sum_univ_three,c,s,heq]
  let N := Uᵀ*M0
  have hN : Proper N := proper_mul (proper_transpose hU) hM
  have hfix : column N 2=basisV 2 := by
    change column (Uᵀ*M0) 2=basisV 2
    rw [col_mul,←hcol,←basis_col,ortho_invVec hU.1]
  obtain ⟨a,b,hab,hrot⟩ := fixes_axis_is_Z hN hfix
  refine ⟨c,s,a,b,hc,hab,?_⟩
  change M0=U*Zrot a b
  rw [←hrot]
  change M0=U*(Uᵀ*M0)
  rw [←Matrix.mul_assoc,ortho_right hU.1,Matrix.one_mul]

theorem euler_equator (c s a b : ℝ) : (Zrot c s*Yrot 0 1*Zrot a b) 2 2=0 := by
  simp [Zrot,Yrot,Matrix.mul_apply,Fin.sum_univ_three]

/-- Contact coordinates after putting the source edge and host normal on
the third axes of two proper frames. -/
theorem frame_contact (u e : V) (hu : u≠0) (he : e≠0) (R : M) :
    dot u (R *ᵥ e)=0 ↔ ((frame u)ᵀ*R*frame e) 2 2=0 := by
  let A := frame e
  let B := frame u
  have he' : e=vlen e • column A 2 := frame_axis he
  have hu' : u=vlen u • column B 2 := frame_axis hu
  have hval : dot (column B 2) (R *ᵥ column A 2)=((Bᵀ*R)*A) 2 2 := by
    rw [Matrix.mul_assoc]
    rfl
  have hexp : dot u (R *ᵥ e)=vlen e*(vlen u*((Bᵀ*R)*A) 2 2) := by
    conv_lhs => rw [he',hu']
    rw [Matrix.mulVec_smul,dot_smul,dot_smul_left,hval]
  rw [hexp]
  change vlen e*(vlen u*((Bᵀ*R)*A) 2 2)=0 ↔ ((Bᵀ*R)*A) 2 2=0
  have hepos := vlen_pos he
  have hupos := vlen_pos hu
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h|h
    · exact False.elim (ne_of_gt hepos h)
    · exact (mul_eq_zero.mp h).resolve_left (ne_of_gt hupos)
  · intro h
    rw [h,mul_zero,mul_zero]

noncomputable def euler (u e : V) (c s a b : ℝ) : M :=
  frame u*Zrot c s*Yrot 0 1*Zrot a b*(frame e)ᵀ

theorem euler_proper {u e : V} (hu : u≠0) (he : e≠0) {c s a b : ℝ}
    (hc : c^2+s^2=1) (ha : a^2+b^2=1) :
    Proper (euler u e c s a b) :=
  proper_mul (proper_mul (proper_mul (proper_mul (frame_proper hu) (Zproper hc))
    (Yproper (by norm_num))) (Zproper ha)) (proper_transpose (frame_proper he))

theorem euler_contact {u e : V} (hu : u≠0) (he : e≠0) (c s a b : ℝ) :
    dot u (euler u e c s a b *ᵥ e)=0 := by
  apply (frame_contact u e hu he _).mpr
  unfold euler
  have hB := (frame_proper hu).1
  have hA := (frame_proper he).1
  unfold Ortho at hB hA
  simp only [Matrix.mul_assoc]
  -- cancellable frame identities on both sides
  rw [hA,Matrix.mul_one]
  rw [←Matrix.mul_assoc (frame u)ᵀ, hB,Matrix.one_mul]
  simpa only [Matrix.mul_assoc] using euler_equator c s a b

theorem contact_euler {u e : V} (hu : u≠0) (he : e≠0) {R : M}
    (hR : Proper R) (h : dot u (R *ᵥ e)=0) :
    ∃ c s a b : ℝ,c^2+s^2=1 ∧ a^2+b^2=1 ∧ R=euler u e c s a b := by
  let A := frame e
  let B := frame u
  let M0 := Bᵀ*R*A
  have hM : Proper M0 := proper_mul (proper_mul (proper_transpose (frame_proper hu)) hR) (frame_proper he)
  obtain ⟨c,s,a,b,hc,ha,hM0⟩ := equator_euler hM ((frame_contact u e hu he R).mp h)
  refine ⟨c,s,a,b,hc,ha,?_⟩
  have hB : B*Bᵀ=1 := ortho_right (frame_proper hu).1
  have hA : A*Aᵀ=1 := ortho_right (frame_proper he).1
  have h1 : B*M0*Aᵀ=R := by
    calc
      _ = ((B*Bᵀ)*R)*(A*Aᵀ) := by unfold M0; simp only [Matrix.mul_assoc]
      _ = R := by rw [hB,hA,Matrix.one_mul,Matrix.mul_one]

  rw [←h1,hM0]
  simp [euler,A,B,Matrix.mul_assoc]

#print axioms TetraGeom.contact_euler
#print axioms TetraGeom.euler_contact
end TetraGeom
