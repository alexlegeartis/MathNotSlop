module
public import Rotations
public import Mathlib.Analysis.Real.Sqrt
@[expose] public section
open scoped Matrix BigOperators
open Matrix Finset
namespace TetraGeom

theorem dot_exp (u v : V) : dot u v=u 0*v 0+u 1*v 1+u 2*v 2 := by
  simp [dot,Fin.sum_univ_three]
theorem dot_comm (u v : V) : dot u v=dot v u := by simp [dot,mul_comm]
theorem dot_smul_left (u v : V) (r : ℝ) : dot (r • u) v=r*dot u v := by rw [dot_comm,dot_smul,dot_comm]
theorem dot_nonneg (u : V) : 0≤dot u u := Finset.sum_nonneg fun _ _=>mul_self_nonneg _
theorem dot_self_pos {u : V} (hu : u≠0) : 0<dot u u := by
  by_contra! h
  apply hu
  funext i
  change u i=0
  have hh := Finset.single_le_sum (f:=fun i=>u i*u i) (fun i _=>mul_self_nonneg (u i)) (mem_univ i)
  change _ ≤ dot u u at hh
  have h0 := hh.trans h
  nlinarith
noncomputable def vlen (u : V) : ℝ := Real.sqrt (dot u u)
theorem vlen_pos {u : V} (hu : u≠0) : 0<vlen u := Real.sqrt_pos.2 (dot_self_pos hu)
theorem vlen_sq (u : V) : vlen u^2=dot u u := Real.sq_sqrt (dot_nonneg _)
noncomputable def unitV (u : V) : V := (vlen u)⁻¹ • u
theorem unitV_unit {u : V} (hu : u≠0) : dot (unitV u) (unitV u)=1 := by
  unfold unitV
  rw [dot_smul,dot_smul_left,←vlen_sq]
  field_simp [ne_of_gt (vlen_pos hu)]
theorem unitV_scale {u : V} (hu : u≠0) : vlen u • unitV u=u := by
  unfold unitV
  rw [smul_smul,mul_inv_cancel₀ (ne_of_gt (vlen_pos hu)),one_smul]

def cross (u v : V) : V := ![u 1*v 2-u 2*v 1,u 2*v 0-u 0*v 2,u 0*v 1-u 1*v 0]

theorem cross_orth_left (u v : V) : dot u (cross u v)=0 := by rw [dot_exp]; simp [cross]; ring
theorem cross_orth_right (u v : V) : dot v (cross u v)=0 := by rw [dot_exp]; simp [cross]; ring
theorem cross_sq (u v : V) :
    dot (cross u v) (cross u v)=dot u u*dot v v-(dot u v)^2 := by
  simp only [dot_exp]
  simp [cross]
  ring

def cols (x y z : V) : M := fun i j=>![x i,y i,z i] j
theorem cols_col0 (x y z : V) : column (cols x y z) 0=x := rfl
theorem cols_col1 (x y z : V) : column (cols x y z) 1=y := rfl
theorem cols_col2 (x y z : V) : column (cols x y z) 2=z := rfl
theorem cols_det (x y z : V) : (cols x y z).det=dot y (cross z x) := by
  rw [Matrix.det_fin_three,dot_exp]
  simp [cols,cross]
  ring
theorem dot_col_mul (A : M) (i j : Fin 3) : (Aᵀ*A) i j=dot (column A i) (column A j) := rfl

theorem orthonormal_cols {x z : V} (hx : dot x x=1) (hz : dot z z=1) (horth : dot x z=0) :
    Proper (cols x (cross z x) z) := by
  have hn : dot (cross z x) (cross z x)=1 := by
    rw [cross_sq,hx,hz,dot_comm z x,horth]
    norm_num
  have h1 := cross_orth_right z x
  have h2 := cross_orth_left z x
  constructor
  · ext i j
    rw [dot_col_mul]
    fin_cases i <;> fin_cases j <;> simp [cols_col0,cols_col1,cols_col2,hx,hz,hn,horth,h1,h2] <;> try rw [dot_comm] <;> simp [horth,h1,h2]
  · rwa [cols_det]

/-- Explicit first vector of a proper orthonormal frame ending in a
specified unit z. Only arithmetic, a square root and a zero test. -/
noncomputable def transverse (z : V) : V :=
  if z 0^2+z 1^2=0 then basisV 0
  else ![-z 1 / Real.sqrt (z 0^2+z 1^2),z 0 / Real.sqrt (z 0^2+z 1^2),0]

theorem transverse_unit (z : V) : dot (transverse z) (transverse z)=1 := by
  unfold transverse
  split_ifs with h
  · simp [dot_exp,basisV]
  · have hpos : 0<z 0^2+z 1^2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    have hs := Real.sq_sqrt hpos.le
    have hne := ne_of_gt (Real.sqrt_pos.mpr hpos)
    rw [dot_exp]
    simp
    field_simp [hne]
    nlinarith

theorem transverse_orth (z : V) : dot (transverse z) z=0 := by
  unfold transverse
  split_ifs with h
  · have h0 : z 0=0 := by nlinarith [sq_nonneg (z 1)]
    simp [dot_exp,basisV,h0]
  · have hpos : 0<z 0^2+z 1^2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    have hne := ne_of_gt (Real.sqrt_pos.mpr hpos)
    rw [dot_exp]
    simp
    field_simp [hne]
    ring

noncomputable def frame (v : V) : M :=
  let z:=unitV v
  let x:=transverse z
  cols x (cross z x) z
theorem frame_proper {v : V} (hv : v≠0) : Proper (frame v) :=
  orthonormal_cols (transverse_unit _) (unitV_unit hv) (transverse_orth _)
theorem frame_axis {v : V} (hv : v≠0) : v=vlen v • column (frame v) 2 := (unitV_scale hv).symm

theorem normal_ne (P : Tet) (i : Fin 4) : P.normal i≠0 := by
  refine Fin.cases ?_ (fun j=>?_) i
  · intro h
    have hh := normal_zero_dot P (P.B *ᵥ basisV 0)
    rw [h,P.LBx] at hh
    simp [dot,basisV] at hh
  · intro h
    have hh := normal_succ_dot P j (P.B *ᵥ basisV j)
    rw [h,P.LBx] at hh
    simp [dot,basisV] at hh

#print axioms TetraGeom.frame_proper
#print axioms TetraGeom.frame_axis
end TetraGeom
