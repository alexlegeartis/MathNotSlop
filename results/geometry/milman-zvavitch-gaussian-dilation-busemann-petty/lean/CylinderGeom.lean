import GeometryBase

namespace MZ
open Real MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology InnerProductSpace Pointwise
noncomputable section

def cross {n:ℕ} (a:Sphere n) (x:Vec n) : Vec n :=
  x-⟪(a:Vec n),x⟫_ℝ • (a:Vec n)

theorem cross_smul {n:ℕ} (a:Sphere n) (t:ℝ) (x:Vec n) :
    cross a (t•x)=t•cross a x := by
  unfold cross
  rw [real_inner_smul_right,smul_sub,smul_smul]

theorem cross_add {n:ℕ} (a:Sphere n) (x y:Vec n) :
    cross a (x+y)=cross a x+cross a y := by
  unfold cross
  rw [inner_add_right,add_smul]
  abel

theorem cross_norm_sq {n:ℕ} (a v:Sphere n) :
    ‖cross a (v:Vec n)‖^2=1-⟪(a:Vec n),(v:Vec n)⟫_ℝ^2 := by
  unfold cross
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm (v:Vec n) (a:Vec n),
    norm_smul,Real.norm_eq_abs,norm_sphere a,norm_sphere v,mul_one,sq_abs]
  ring

theorem cross_norm {n:ℕ} (a v:Sphere n) :
    ‖cross a (v:Vec n)‖=Real.sqrt (1-latitude a v^2) := by
  have he:‖cross a (v:Vec n)‖^2=1-latitude a v^2:=by
    rw [cross_norm_sq,latitude,sq_abs]
  rw [←he,Real.sqrt_sq (norm_nonneg _)]

def Cylinder {n:ℕ} (a:Sphere n) : Set (Vec n) :=
  {x| |⟪(a:Vec n),x⟫_ℝ|≤1 ∧ ‖cross a x‖≤1}

def cylRadius {n:ℕ} (a:Sphere n) : Radius n := fun v=>rho0 (latitude a v)

theorem cyl_cont {n:ℕ} (a:Sphere n) : Continuous (cylRadius a) :=
  rho0_cont.comp (lat_cont a)

theorem cyl_pos {n:ℕ} (a:Sphere n) : ∀v,0<cylRadius a v := fun v=>rho0_pos _

theorem cyl_even {n:ℕ} (a:Sphere n) : ∀v,cylRadius a (opp v)=cylRadius a v := by
  intro v; simp [cylRadius,lat_opp]

theorem cyl_lower {n:ℕ} (a v:Sphere n) : 1≤cylRadius a v := by
  have h0:=lat_nonneg a v
  have h1:=lat_le a v
  have hs:Real.sqrt (1-latitude a v^2)≤1:=by
    apply (Real.sqrt_le_iff).2
    exact ⟨by norm_num,by nlinarith [sq_nonneg (latitude a v)]⟩
  unfold cylRadius rho0
  rw [abs_of_nonneg h0,inv_eq_one_div,le_div_iff₀ (by simpa [abs_of_nonneg h0] using rho_denom_pos (latitude a v))]
  simpa using max_le hs h1

theorem cylinder_ray {n:ℕ} (a v:Sphere n) {t:ℝ} (ht:0≤t) :
    t•(v:Vec n)∈Cylinder a ↔ t≤cylRadius a v := by
  unfold Cylinder
  simp only [mem_setOf_eq,real_inner_smul_right,abs_mul,abs_of_nonneg ht,cross_smul,norm_smul,Real.norm_eq_abs,cross_norm]
  unfold cylRadius rho0
  rw [abs_of_nonneg (lat_nonneg a v),inv_eq_one_div,
    le_div_iff₀ (by simpa [abs_of_nonneg (lat_nonneg a v)] using rho_denom_pos (latitude a v))]
  change t*latitude a v≤1 ∧ t*Real.sqrt (1-latitude a v^2)≤1 ↔ t*max (Real.sqrt (1-latitude a v^2)) (latitude a v)≤1
  constructor
  · intro h
    rcases le_total (Real.sqrt (1-latitude a v^2)) (latitude a v) with hh|hh
    · rw [max_eq_right hh]; exact h.1
    · rw [max_eq_left hh]; exact h.2
  · intro h
    exact ⟨(mul_le_mul_of_nonneg_left (le_max_right ..) ht).trans h,
      (mul_le_mul_of_nonneg_left (le_max_left ..) ht).trans h⟩

theorem cylinder_exact {n:ℕ} (a:Sphere n) : radialSet (cylRadius a) 1=Cylinder a := by
  ext x
  constructor
  · rintro ⟨v,t,ht0,ht,rfl⟩
    rw [one_mul] at ht
    exact (cylinder_ray a v ht0).2 ht
  · intro hx
    by_cases h:x=0
    · subst x
      exact ⟨a,0,le_refl _,by simpa using (cyl_pos a a).le,by simp⟩
    · let v:=unitVec x h
      have he:‖x‖•(v:Vec n)=x:=unit_decomp x h
      have hx':‖x‖•(v:Vec n)∈Cylinder a:=he.symm▸hx
      exact ⟨v,‖x‖,norm_nonneg _,by rw [one_mul]; exact (cylinder_ray a v (norm_nonneg _)).mp hx',he.symm⟩

theorem cylinder_convex {n:ℕ} (a:Sphere n) : Convex ℝ (Cylinder a) := by
  intro x hx y hy s t hs ht hst
  change |⟪(a:Vec n),x⟫_ℝ|≤1 ∧ ‖cross a x‖≤1 at hx
  change |⟪(a:Vec n),y⟫_ℝ|≤1 ∧ ‖cross a y‖≤1 at hy
  change |⟪(a:Vec n),s•x+t•y⟫_ℝ|≤1 ∧ ‖cross a (s•x+t•y)‖≤1
  constructor
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    calc
      _≤|s*⟪(a:Vec n),x⟫_ℝ|+|t*⟪(a:Vec n),y⟫_ℝ| := abs_add_le _ _
      _=s*|⟪(a:Vec n),x⟫_ℝ|+t*|⟪(a:Vec n),y⟫_ℝ|:=by rw [abs_mul,abs_mul,abs_of_nonneg hs,abs_of_nonneg ht]
      _≤s*1+t*1:=add_le_add (mul_le_mul_of_nonneg_left hx.1 hs) (mul_le_mul_of_nonneg_left hy.1 ht)
      _=1:=by linarith
  · rw [cross_add,cross_smul,cross_smul]
    calc
      _≤‖s•cross a x‖+‖t•cross a y‖:=norm_add_le _ _
      _=s*‖cross a x‖+t*‖cross a y‖:=by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs,abs_of_nonneg ht]
      _≤s*1+t*1:=add_le_add (mul_le_mul_of_nonneg_left hx.2 hs) (mul_le_mul_of_nonneg_left hy.2 ht)
      _=1:=by linarith

theorem cylinder_body {n:ℕ} (a:Sphere n) : Body (radialSet (cylRadius a) 1) :=
  ⟨radial_compact (cyl_cont a) (cyl_pos a),by rw [cylinder_exact]; exact cylinder_convex a,
    radial_origin a zero_lt_one (cyl_lower a),radial_symm (cyl_even a)⟩

def spread {n:ℕ} (a u:Sphere n) : ℝ := 1-latitude a u^2

theorem spread_bounds {n:ℕ} (a u:Sphere n) : 0≤spread a u ∧ spread a u≤1 := by
  unfold spread
  constructor <;> nlinarith [lat_nonneg a u,lat_le a u,mul_nonneg (lat_nonneg a u) (sub_nonneg.mpr (lat_le a u)),sq_nonneg (latitude a u)]

theorem spread_zero {n:ℕ} (a u:Sphere n) (h:spread a u=0) (v:Equator u) :
    latitude a (eqIncl v)=0 := by
  have hsq:‖cross u (a:Vec n)‖^2=0:=by
    rw [cross_norm_sq,real_inner_comm (a:Vec n) (u:Vec n)]
    simpa [spread,latitude,sq_abs] using h
  have hx:cross u (a:Vec n)=0:=by
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (cross u (a:Vec n))]
  have ha:(a:Vec n)=⟪(u:Vec n),(a:Vec n)⟫_ℝ • (u:Vec n):=sub_eq_zero.mp hx
  unfold latitude
  rw [ha,real_inner_smul_left,eqIncl_orth,mul_zero,abs_zero]

/-- Smooth even axial extension, equal on the sphere to w0(abs inner)
because w0 vanishes on the nonpositive half-line. -/
def axialExt {n:ℕ} (a:Sphere n) (w0:ℝ→ℝ) (x:Vec n) : ℝ :=
  w0 ⟪(a:Vec n),x⟫_ℝ + w0 (-⟪(a:Vec n),x⟫_ℝ)

theorem axial_smooth {n:ℕ} (a:Sphere n) {w0:ℝ→ℝ} (h:ContDiff ℝ ∞ w0) :
    ContDiff ℝ ∞ (axialExt a w0) := by
  have hc:ContDiff ℝ ∞ (innerSL ℝ (a:Vec n)):=ContinuousLinearMap.contDiff _
  exact (h.comp hc).add (h.comp hc.neg)

theorem axial_even {n:ℕ} (a:Sphere n) (w0:ℝ→ℝ) : ∀x,axialExt a w0 (-x)=axialExt a w0 x := by
  intro x; simp [axialExt,inner_neg_right,add_comm]

theorem axial_eq_latitude {n:ℕ} (a v:Sphere n) {w0:ℝ→ℝ} (hz:∀x≤0,w0 x=0) :
    axialExt a w0 (v:Vec n)=w0 (latitude a v) := by
  unfold axialExt latitude
  rcases le_total 0 ⟪(a:Vec n),(v:Vec n)⟫_ℝ with hh|hh
  · rw [abs_of_nonneg hh,hz (-⟪(a:Vec n),(v:Vec n)⟫_ℝ) (neg_nonpos.mpr hh),add_zero]
  · rw [abs_of_nonpos hh,hz ⟪(a:Vec n),(v:Vec n)⟫_ℝ hh,zero_add]

end
end MZ
