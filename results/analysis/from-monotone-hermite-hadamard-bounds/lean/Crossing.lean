import ExpBound
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.IntermediateValue

namespace FromHH
open Set Filter

/-- The first comparison, scaled by a positive factor. -/
noncomputable def F (x : ℝ) : ℝ := Real.exp x*(1-x^2/10)+Real.exp (x/4)*(x^2/10-x)-1
noncomputable def F1 (x : ℝ) : ℝ := Real.exp x*(1-x^2/10-x/5)+Real.exp (x/4)*(x^2/40-x/20-1)
noncomputable def F2 (x : ℝ) : ℝ := Real.exp x*(4/5-2*x/5-x^2/10)+Real.exp (x/4)*(x^2/160+3*x/80-3/10)
noncomputable def F3 (x : ℝ) : ℝ := Real.exp x*(2/5-3*x/5-x^2/10)+Real.exp (x/4)*(x^2/640+7*x/320-3/80)
noncomputable def F4 (x : ℝ) : ℝ := Real.exp x*(-1/5-4*x/5-x^2/10)+Real.exp (x/4)*(x^2/2560+11*x/1280+1/80)

/-- Differentiation for any quadratic multiplied by an exponential. -/
theorem exp_quadratic_deriv (A B C l x : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (l*t)*(A+B*t+C*t^2))
      (Real.exp (l*x)*(l*(A+B*x+C*x^2)+B+2*C*x)) x := by
  have h1 := ((hasDerivAt_id x).const_mul l).exp
  have h2 := ((hasDerivAt_const x A).add ((hasDerivAt_id x).const_mul B)).add
    (((hasDerivAt_id x).pow 2).const_mul C)
  convert h1.mul h2 using 1 <;> first | rfl | (funext t; simp [Pi.pow_apply,id]; ring) | ((try simp [id]); ring)

theorem F_deriv (x : ℝ) : HasDerivAt F (F1 x) x := by
  have h := ((exp_quadratic_deriv 1 0 (-1/10) 1 x).add
    (exp_quadratic_deriv 0 (-1) (1/10) (1/4) x)).sub_const 1
  convert h using 1 <;> first | rfl | (funext t; simp [F,F1,div_eq_mul_inv]; ring_nf) | ((try simp [F,F1,div_eq_mul_inv]); ring_nf)

theorem F1_deriv (x : ℝ) : HasDerivAt F1 (F2 x) x := by
  have h := (exp_quadratic_deriv 1 (-1/5) (-1/10) 1 x).add
    (exp_quadratic_deriv (-1) (-1/20) (1/40) (1/4) x)
  convert h using 1 <;> first | rfl | (funext t; simp [F1,F2,div_eq_mul_inv]; ring_nf) | ((try simp [F1,F2,div_eq_mul_inv]); ring_nf)

theorem F2_deriv (x : ℝ) : HasDerivAt F2 (F3 x) x := by
  have h := (exp_quadratic_deriv (4/5) (-2/5) (-1/10) 1 x).add
    (exp_quadratic_deriv (-3/10) (3/80) (1/160) (1/4) x)
  convert h using 1 <;> first | rfl | (funext t; simp [F2,F3,div_eq_mul_inv]; ring_nf) | ((try simp [F2,F3,div_eq_mul_inv]); ring_nf)

theorem F3_deriv (x : ℝ) : HasDerivAt F3 (F4 x) x := by
  have h := (exp_quadratic_deriv (2/5) (-3/5) (-1/10) 1 x).add
    (exp_quadratic_deriv (-3/80) (7/320) (1/640) (1/4) x)
  convert h using 1 <;> first | rfl | (funext t; simp [F3,F4,div_eq_mul_inv]; ring_nf) | ((try simp [F3,F4,div_eq_mul_inv]); ring_nf)

theorem F4_neg {x : ℝ} (hx : 0≤x) : F4 x<0 := by
  have hpos : 0≤x^2/2560+11*x/1280+1/80 := by positivity
  have he := Real.exp_le_exp.mpr (show x/4≤x by linarith)
  have H := mul_le_mul_of_nonneg_right he hpos
  unfold F4
  have hlt : -1/5-4*x/5-x^2/10+(x^2/2560+11*x/1280+1/80)<0 := by
    nlinarith [sq_nonneg x]
  have HH := mul_neg_of_pos_of_neg (Real.exp_pos x) hlt
  linarith

noncomputable def H (x : ℝ) : ℝ := x*F1 x-3*F x
noncomputable def H1 (x : ℝ) : ℝ := x*F2 x-2*F1 x
noncomputable def H2 (x : ℝ) : ℝ := x*F3 x-F2 x

theorem H_deriv (x : ℝ) : HasDerivAt H (H1 x) x := by
  have h := ((hasDerivAt_id x).mul (F1_deriv x)).sub ((F_deriv x).const_mul 3)
  convert h using 1 <;> first | rfl | (funext t; simp [H,H1,id]; ring) | ((try simp [H,H1,id]); ring)

theorem H1_deriv (x : ℝ) : HasDerivAt H1 (H2 x) x := by
  have h := ((hasDerivAt_id x).mul (F2_deriv x)).sub ((F1_deriv x).const_mul 2)
  convert h using 1 <;> first | rfl | (funext t; simp [H1,H2,id]; ring) | ((try simp [H1,H2,id]); ring)

theorem H2_deriv (x : ℝ) : HasDerivAt H2 (x*F4 x) x := by
  have h := ((hasDerivAt_id x).mul (F3_deriv x)).sub (F2_deriv x)
  convert h using 1 <;> first | rfl | (funext t; simp [H2,id]; ring) | ((try simp [H2,id]) <;> ring)

theorem H2_neg {x : ℝ} (hx : 0≤x) : H2 x≤ -(1/2) := by
  have hm : AntitoneOn H2 (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun z _ ↦ (H2_deriv z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (H2_deriv z).hasDerivWithinAt)
    intro z hz
    have hz0 : 0≤z := interior_subset hz
    exact mul_nonpos_of_nonneg_of_nonpos hz0 (F4_neg hz0).le
  have h := hm (show (0:ℝ)∈Ici 0 from Set.mem_Ici.mpr le_rfl) hx hx
  have h0 : H2 0= -(1/2) := by norm_num [H2,F2,F3]
  rwa [h0] at h

theorem H1_neg {x : ℝ} (hx : 0<x) : H1 x<0 := by
  have hm : StrictAntiOn H1 (Ici 0) := by
    apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0)
      (fun z _ ↦ (H1_deriv z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (H1_deriv z).hasDerivWithinAt)
    intro z hz
    linarith [H2_neg (show 0≤z from interior_subset hz)]
  have h := hm (show (0:ℝ)∈Ici 0 from Set.mem_Ici.mpr le_rfl) hx.le hx
  have h0 : H1 0=0 := by norm_num [H1,F1,F2]
  rwa [h0] at h

theorem H_neg {x : ℝ} (hx : 0<x) : H x<0 := by
  have hm : StrictAntiOn H (Ici 0) := by
    apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0)
      (fun z _ ↦ (H_deriv z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (H_deriv z).hasDerivWithinAt)
    intro z hz
    rw [interior_Ici] at hz
    exact H1_neg hz
  have h := hm (show (0:ℝ)∈Ici 0 from Set.mem_Ici.mpr le_rfl) hx.le hx
  have h0 : H 0=0 := by norm_num [H,F,F1]
  rwa [h0] at h

theorem F_over_cube_strict : StrictAntiOn (fun x ↦ F x/x^3) (Ioi 0) := by
  have hd (x : ℝ) (hx : 0<x) : HasDerivAt (fun t ↦ F t/t^3) (H x/x^4) x := by
    have h := (F_deriv x).div ((hasDerivAt_id x).pow 3) (pow_ne_zero _ hx.ne')
    change HasDerivAt (fun t ↦ F t/t^3) ((F1 x*x^3-F x*((3:ℝ)*x^(3-1)*1))/(x^3)^2) x at h
    have he : (F1 x*x^3-F x*((3:ℝ)*x^(3-1)*1))/(x^3)^2=H x/x^4 := by
      unfold H; field_simp [hx.ne']; ring
    rwa [he] at h
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
    (fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt)
  · intro z hz; exact (hd z (interior_subset hz)).hasDerivWithinAt
  · intro z hz
    have h : 0<z := interior_subset hz
    exact div_neg_of_neg_of_pos (H_neg h) (by positivity)

theorem T_identity {x B : ℝ} (hx : 0<x) (hB : B<1) :
    T x B=(Real.exp x-1-x*Real.exp (B*x))/(Real.exp x-Real.exp (B*x)) := by
  have hE : Real.exp ((1-B)*x)*Real.exp (B*x)=Real.exp x := by
    rw [←Real.exp_add]; congr 1; ring
  have hN : Real.exp (-B*x)*Real.exp (B*x)=1 := by
    rw [←Real.exp_add]; convert Real.exp_zero using 1 <;> ring
  have hp : Real.exp (B*x)<Real.exp x := Real.exp_lt_exp.mpr (by nlinarith)
  have hQ : 1<Real.exp ((1-B)*x) := by
    have H := Real.exp_lt_exp.mpr (show (0:ℝ)<(1-B)*x from mul_pos (sub_pos.mpr hB) hx)
    simpa using H
  let Z := Real.exp ((1-B)*x)
  let E := Real.exp (B*x)
  let N := x-(1-Real.exp (-B*x))
  have hZ : Z-1≠0 := ne_of_gt (sub_pos.mpr hQ)
  have hEp : 0<E := Real.exp_pos _
  have hn : (Z-1-N)*E=Real.exp x-1-x*E := by dsimp [Z,E,N]; nlinarith [hE,hN]
  have he : (Z-1)*E=Real.exp x-E := by dsimp [Z,E]; linarith [hE]
  change 1-N/(Z-1)=(Real.exp x-1-x*E)/(Real.exp x-E)
  calc
    _ = (Z-1-N)/(Z-1) := by field_simp [hZ]
    _ = ((Z-1-N)*E)/((Z-1)*E) := by field_simp [hZ,hEp.ne'] <;> ring
    _ = _ := by rw [hn,he]

theorem F_compare {x : ℝ} (hx : 0<x) :
    0≤F x ↔ x^2/10≤T x (1/4) := by
  rw [T_identity hx (by norm_num)]
  have hp : 0<Real.exp x-Real.exp ((1/4:ℝ)*x) := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  rw [le_div_iff₀ hp]
  unfold F
  have he : x/4=(1/4:ℝ)*x := by ring
  rw [he]
  constructor <;> intro H <;> nlinarith

theorem F_one_pos : 0<F 1 := by
  have h := T_lower (x:=1) (B:=1/4) (by norm_num) (by norm_num) (by norm_num)
  rw [T_identity (x:=1) (B:=1/4) (by norm_num) (by norm_num)] at h
  have hp : 0<Real.exp 1-Real.exp ((1/4:ℝ)*1) := sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))
  have h' := (le_div_iff₀ hp).1 h
  have h'' : (1/10:ℝ) < (1-2*(1/4))*1/(2*(1-1/4)+(1-1/4)^2*1) := by norm_num
  have H := mul_lt_mul_of_pos_right h'' hp
  unfold F
  norm_num at h' H ⊢
  linarith

theorem F_sqrt_neg : F (Real.sqrt 10)<0 := by
  have hx : 1<Real.sqrt 10 := by
    have h := Real.sq_sqrt (show (0:ℝ)≤10 by norm_num)
    nlinarith [Real.sqrt_nonneg (10:ℝ)]
  unfold F; rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤10)]
  have H := mul_neg_of_pos_of_neg (Real.exp_pos (Real.sqrt 10/4)) (show (10:ℝ)/10-Real.sqrt 10<0 by linarith)
  nlinarith

theorem root_exists : ∃ t : ℝ, 0<t ∧ t<Real.sqrt 10 ∧ F t=0 := by
  have h : 1≤Real.sqrt 10 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤10),Real.sqrt_nonneg (10:ℝ)]
  have hc : Continuous F := continuous_iff_continuousAt.mpr (fun x ↦ (F_deriv x).continuousAt)
  have H := intermediate_value_Icc' h hc.continuousOn (show (0:ℝ)∈Icc (F (Real.sqrt 10)) (F 1) from ⟨F_sqrt_neg.le,F_one_pos.le⟩)
  obtain ⟨t,ht,he⟩ := H
  exact ⟨t,by linarith [ht.1], lt_of_le_of_ne ht.2 (fun e ↦ F_sqrt_neg.ne (e ▸ he)),he⟩

theorem root_sign {t : ℝ} (ht : 0<t) (he : F t=0) {x : ℝ} (hx : 0<x) :
    (0≤F x ↔ x≤t) := by
  have ht0 : F t/t^3=0 := by rw [he]; simp
  constructor
  · intro h
    by_contra! hxt
    have hstrict := F_over_cube_strict ht hx hxt
    dsimp at hstrict
    rw [ht0] at hstrict
    exact (not_lt_of_ge (div_nonneg h (by positivity))) hstrict
  · intro h
    rcases lt_or_eq_of_le h with h|rfl
    · have hstrict := F_over_cube_strict hx ht h
      dsimp at hstrict
      rw [ht0] at hstrict
      exact ((div_pos_iff_of_pos_right (show 0<x^3 by positivity)).mp hstrict).le
    · rw [he]

end FromHH
