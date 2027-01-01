import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic
open Real Set Filter
open scoped Classical Topology
namespace Seiffert
noncomputable section

def B (r t : ℝ) : ℝ := ((1+t)^r+(1-t)^r)/2

def M (r t : ℝ) : ℝ := if r=0 then √(1-t^2) else (B r t)^(1/r)

def asinh (t : ℝ) : ℝ := Real.log (t+√(1+t^2))

def T (t : ℝ) : ℝ := if t=0 then 1 else t/Real.arctan t

def P (t : ℝ) : ℝ := if t=0 then 1 else t/Real.arcsin t

def NS (t : ℝ) : ℝ := if t=0 then 1 else t/asinh t

def h (y : ℝ) : ℝ := if y=0 then 1 else Real.arctan (√y)/√y

def g (y : ℝ) : ℝ := 2/h y-1

def F (r y : ℝ) : ℝ := B r (√y)

def lowerG (t : ℝ) : ℝ := 2*P t-1

def rT : ℝ := Real.log 2/Real.log (2*Real.pi/(8-Real.pi))

def rP : ℝ := Real.log 2/Real.log (2*Real.pi/(4-Real.pi))

theorem B_pos (r : ℝ) {t : ℝ} (ht : -1<t) (ht' : t<1) : 0<B r t := by
  unfold B; exact div_pos (add_pos (Real.rpow_pos_of_pos (by linarith : 0<1+t) _) (Real.rpow_pos_of_pos (by linarith : 0<1-t) _)) (by norm_num)

theorem M_pos (r : ℝ) {t : ℝ} (ht : 0≤t) (ht' : t<1) : 0<M r t := by
  unfold M; split_ifs with hr
  · apply Real.sqrt_pos.2; nlinarith [mul_pos (sub_pos.mpr ht') (show 0<1+t by linarith)]
  · exact Real.rpow_pos_of_pos (B_pos r (by linarith) ht') _

theorem B_zero (r : ℝ) : B r 0=1 := by simp [B]

theorem M_at_zero (r : ℝ) : M r 0=1 := by simp [M,B_zero]

theorem M_one (t : ℝ) : M 1 t=1 := by simp [M,B]

theorem B_at_one {r : ℝ} (hr : 0<r) : B r 1=2^(r-1) := by
  rw [B,show (1:ℝ)+1=2 by norm_num,sub_self,Real.zero_rpow hr.ne',add_zero,Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one]

theorem M_at_one {r : ℝ} (hr : 0<r) : M r 1=2^(1-1/r) := by
  rw [M,if_neg hr.ne',B_at_one hr,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  congr 1; field_simp

theorem B_powerM {r t : ℝ} (hr : r≠0) (ht : 0≤B r t) : (M r t)^r=B r t := by
  rw [M,if_neg hr,←Real.rpow_mul ht,one_div,mul_comm, mul_inv_cancel₀ hr,Real.rpow_one]

-- Local continuity on the open t-domain, valid for every order; endpoint continuity is used only for positive orders.
theorem B_cont_pos {r : ℝ} (hr : 0≤r) : Continuous (B r) := by
  unfold B; exact (((Real.continuous_rpow_const hr).comp (continuous_const.add continuous_id)).add
      ((Real.continuous_rpow_const hr).comp (continuous_const.sub continuous_id))).div_const _

theorem M_cont_pos {r : ℝ} (hr : 0<r) : Continuous (M r) := by
  rw [show M r = fun t => (B r t)^(1/r) by funext t; simp [M,hr.ne']]
  exact (Real.continuous_rpow_const (by positivity : 0≤1/r)).comp (B_cont_pos hr.le)

theorem M_cont_t (r : ℝ) {t : ℝ} (ht : -1<t) (ht' : t<1) : ContinuousAt (M r) t := by
  by_cases hr : r=0
  · rw [show M r = fun t => √(1-t^2) by funext t; simp [M,hr]]; fun_prop
  · rw [show M r = fun t => (B r t)^(1/r) by funext t; simp [M,hr]]
    have hb : ContinuousAt (B r) t := by
      unfold B
      apply ContinuousAt.div_const
      exact (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by linarith : 1+t≠0)) |>.add
        ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by linarith : 1-t≠0)))
    exact hb.rpow_const (Or.inl (B_pos r ht ht').ne')

theorem asinh_arg_pos (t : ℝ) : 0<t+√(1+t^2) := by
  have hs : (√(1+t^2))^2=1+t^2 := Real.sq_sqrt (by positivity)
  have hp := Real.sqrt_nonneg (1+t^2)
  nlinarith

theorem asinh_deriv (t : ℝ) : HasDerivAt asinh (1/√(1+t^2)) t := by
  have hpos : 0<√(1+t^2) := Real.sqrt_pos.2 (by positivity)
  have hsq := Real.sq_sqrt (show 0≤1+t^2 by positivity)
  have H := (hasDerivAt_id t).add (((hasDerivAt_const t (1:ℝ)).add ((hasDerivAt_id t).pow 2)).sqrt (by positivity : 1+t^2≠0))
  have H' := H.log (asinh_arg_pos t).ne'
  simp only [id_eq,Pi.add_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSubDiff,pow_one,zero_add,mul_one] at H'
  convert H' using 1
  · rfl
  · field_simp [hpos.ne', (asinh_arg_pos t).ne']
    ring

theorem asinh_zero : asinh 0=0 := by simp [asinh]

theorem asinh_pos {t : ℝ} (ht : 0<t) : 0<asinh t := by
  unfold asinh
  apply Real.log_pos
  have h : 1≤√(1+t^2) := by
    calc 1=√(1:ℝ) := Real.sqrt_one.symm
         _ ≤ _ := Real.sqrt_le_sqrt (by linarith [sq_nonneg t])
  linarith

theorem T_eq {t : ℝ} (ht : 0<t) : T t=t/Real.arctan t := by simp [T,ht.ne']
theorem P_eq {t : ℝ} (ht : 0<t) : P t=t/Real.arcsin t := by simp [P,ht.ne']
theorem NS_eq {t : ℝ} (ht : 0<t) : NS t=t/asinh t := by simp [NS,ht.ne']

theorem h_pos {y : ℝ} (hy : 0≤y) : 0<h y := by
  by_cases h0:y=0
  · simp [h,h0]
  · have hs : 0<√y := Real.sqrt_pos.2 (lt_of_le_of_ne hy (Ne.symm h0))
    rw [h,if_neg h0]; exact div_pos (Real.arctan_pos.2 hs) hs

theorem h_at_zero : h 0=1 := by simp [h]
theorem h_at_one : h 1=Real.pi/4 := by simp [h,Real.arctan_one]

theorem h_at_sq {t : ℝ} (ht : 0<t) : h (t^2)=Real.arctan t/t := by simp [h,Real.sqrt_sq ht.le,ht.ne']

theorem g_at_sq {t : ℝ} (ht : 0<t) : g (t^2)=2*T t-1 := by
  rw [g,h_at_sq ht,T_eq ht]; field_simp [(Real.arctan_pos.2 ht).ne',ht.ne']

theorem F_at_sq (r : ℝ) {t : ℝ} (ht : 0≤t) : F r (t^2)=B r t := by simp [F,Real.sqrt_sq ht]

theorem h_cont : ContinuousOn h (Icc 0 1) := by
  intro y hy
  by_cases h0 : y=0
  · subst y
    have H := (Real.hasDerivAt_arctan 0).tendsto_slope
    have H' : Tendsto (fun t : ℝ => Real.arctan t/t) (𝓝[≠] (0:ℝ)) (𝓝 1) := by
      rw [slope_fun_def_field] at H
      simpa [Real.arctan_zero] using H
    have hs : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℝ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · simpa using (Real.continuous_sqrt.continuousAt (x:= (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact (Real.sqrt_pos.2 (show 0<x from hx)).ne'
    have H2 := H'.comp hs
    have H3 : Tendsto h (𝓝[>] (0:ℝ)) (𝓝 1) := H2.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [Function.comp_def,h,ne_of_gt (show 0<x from hx)])
    have he : ContinuousWithinAt h (Ici 0) 0 := by
      have he' : ContinuousWithinAt h (Ioi 0) 0 := by simpa only [ContinuousWithinAt,h_at_zero] using H3
      have heq : insert (0:ℝ) (Ioi 0) = Ici 0 := by ext z; simp
      rw [←heq]; exact he'.insert
    exact he.mono (by intro x hx; exact hx.1)
  · have hs : √y≠0 := (Real.sqrt_pos.2 (lt_of_le_of_ne hy.1 (Ne.symm h0))).ne'
    have H : ContinuousAt (fun z => Real.arctan (√z)/√z) y := (Real.continuous_arctan.comp Real.continuous_sqrt).continuousAt.div Real.continuous_sqrt.continuousAt hs
    have he : h =ᶠ[𝓝 y] fun z => Real.arctan (√z)/√z := by
      filter_upwards [eventually_ne_nhds h0] with z hz
      simp [h,hz]
    exact (H.congr he.symm).continuousWithinAt

end
end Seiffert
