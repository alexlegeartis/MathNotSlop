import Scalar

namespace MZ
open Real Set
noncomputable section

def z1 : ℝ := Real.sqrt (1/4)
def z2 : ℝ := Real.sqrt (1/2)
def z3 : ℝ := Real.sqrt (3/4)
def threshold : ℝ := Real.sqrt (3/2)

def rho0 (z:ℝ) : ℝ := (max (Real.sqrt (1-z^2)) |z|)⁻¹
def sphereWeight (N:ℕ) (z:ℝ) : ℝ := (Real.sqrt (1-z^2))^(N+1)
def H (N:ℕ) (z:ℝ) : ℝ := rho0 z*sphereWeight N z

theorem z1sq : z1^2=1/4 := Real.sq_sqrt (by norm_num)
theorem z2sq : z2^2=1/2 := Real.sq_sqrt (by norm_num)
theorem z3sq : z3^2=3/4 := Real.sq_sqrt (by norm_num)
theorem z1pos : 0<z1 := Real.sqrt_pos.2 (by norm_num)
theorem z2pos : 0<z2 := Real.sqrt_pos.2 (by norm_num)
theorem z3pos : 0<z3 := Real.sqrt_pos.2 (by norm_num)
theorem z12 : z1<z2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
theorem z23 : z2<z3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
theorem z3lt : z3<1 := by dsimp [z3]; rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem rho_denom_pos (z:ℝ) : 0<max (Real.sqrt (1-z^2)) |z| := by
  by_cases hz:z=0
  · simp [hz]
  · exact (abs_pos.mpr hz).trans_le (le_max_right _ _)
theorem rho0_pos (z:ℝ) : 0<rho0 z := inv_pos.mpr (rho_denom_pos z)
theorem rho0_cont : Continuous rho0 := by
  unfold rho0
  exact (Real.continuous_sqrt.comp (by fun_prop : Continuous (fun z:ℝ=>1-z^2))).max continuous_abs |>.inv₀ (fun z=>(rho_denom_pos z).ne')
theorem sphereWeight_cont (N:ℕ) : Continuous (sphereWeight N) := by
  unfold sphereWeight
  exact (Real.continuous_sqrt.comp (by fun_prop : Continuous (fun z:ℝ=>1-z^2))).pow _
theorem H_cont (N:ℕ) : Continuous (H N) := rho0_cont.mul (sphereWeight_cont _)

theorem rho1 : rho0 z1=z3⁻¹ := by
  unfold rho0
  rw [z1sq,abs_of_pos z1pos,show 1-(1:ℝ)/4=3/4 by ring,←z3,max_eq_left (z12.le.trans z23.le)]
theorem rho2 : rho0 z2=z2⁻¹ := by
  unfold rho0
  rw [z2sq,abs_of_pos z2pos,show 1-(1:ℝ)/2=1/2 by ring,←z2,max_self]
theorem rho3 : rho0 z3=z3⁻¹ := by
  unfold rho0
  rw [z3sq,abs_of_pos z3pos,show 1-(3:ℝ)/4=1/4 by ring,←z1,max_eq_right (z12.le.trans z23.le)]

theorem rho1_lt : rho0 z1<threshold := by
  rw [rho1]
  have h:z3*threshold=Real.sqrt (9/8):=by
    unfold z3 threshold
    rw [←Real.sqrt_mul (show 0≤(3:ℝ)/4 by norm_num)]
    congr 1 <;> norm_num
  have hh:1<Real.sqrt (9/8):=by
    rw [←Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [inv_eq_one_div,div_lt_iff₀ z3pos]
  rw [mul_comm, h]
  exact hh
theorem rho3_lt : rho0 z3<threshold := by rw [rho3,←rho1]; exact rho1_lt
theorem rho2_gt : threshold<rho0 z2 := by
  rw [rho2]
  have h:z2*threshold=Real.sqrt (3/4):=by
    unfold z2 threshold
    rw [←Real.sqrt_mul (show 0≤(1:ℝ)/2 by norm_num)]
    congr 1 <;> norm_num
  rw [inv_eq_one_div,lt_div_iff₀ z2pos,mul_comm,h]
  exact z3lt

theorem H1 (N:ℕ) : H N z1=ker N 1 (1/4) := by
  unfold H sphereWeight ker
  rw [rho1,z1sq,show 1-(1:ℝ)/4=3/4 by ring,←z3,pow_succ]
  calc
    _=z3^N*(z3⁻¹*z3):=by ring
    _=z3^N:=by rw [inv_mul_cancel₀ z3pos.ne',mul_one]

theorem H2 (N:ℕ) : H N z2=ker N 1 (1/2) := by
  unfold H sphereWeight ker
  rw [rho2,z2sq,show 1-(1:ℝ)/2=1/2 by ring,←z2,pow_succ]
  calc
    _=z2^N*(z2⁻¹*z2):=by ring
    _=z2^N:=by rw [inv_mul_cancel₀ z2pos.ne',mul_one]

theorem H3_lt (N:ℕ) : H N z3<ker N 1 (3/4) := by
  unfold H sphereWeight ker
  rw [rho3,z3sq,show 1-(3:ℝ)/4=1/4 by ring,←z1,pow_succ]
  have h:z3⁻¹*z1<1:=by rw [inv_mul_eq_div,div_lt_one z3pos]; exact z12.trans z23
  calc
    _=z1^N*(z3⁻¹*z1):=by ring
    _<z1^N*1:=mul_lt_mul_of_pos_left h (pow_pos z1pos _)
    _=z1^N:=mul_one _

/-- Strict volume-pairing reversal of the signed three masses. -/
theorem atom_gap {N:ℕ} (hN:0<N) :
    coefA N*H N z1-H N z2+coefC N*H N z3<0 := by
  have he:=G_one N
  unfold G at he
  rw [H1,H2]
  linarith [mul_lt_mul_of_pos_left (H3_lt N) (C_pos hN)]

end
end MZ
