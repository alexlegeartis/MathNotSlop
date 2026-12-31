import Hyperbolic
import Crossing
noncomputable section
open Real Set Filter Function
open scoped Topology Raissouli
namespace Raissouli

-- We reduce the sign change of sinh²(u)-u² cosh(u) to
-- three successive elementary derivative tests.
def bFun (u:ℝ) : ℝ := 2*u*C u-3*S u
def bpFun (u:ℝ) : ℝ := 2*u*S u-C u
def aFun (u:ℝ) : ℝ := u*((C u)^2+1)-2*S u*C u
def gFun (u:ℝ) : ℝ := 2*Real.log (Sratio u)-Real.log (C u)

theorem b_deriv (u:ℝ) : HasDerivAt bFun (bpFun u) u := by
  have H := (((hasDerivAt_id u).const_mul 2).mul (cosh_deriv u)).sub ((sinh_deriv u).const_mul 3)
  have he : 2*1*C u+2*u*S u-3*C u=bpFun u := by unfold bpFun; ring
  change HasDerivAt (fun x:ℝ=>2*x*C x-3*S x) (2*1*C u+2*u*S u-3*C u) u at H
  rw [he] at H
  exact H

theorem bp_deriv (u:ℝ) : HasDerivAt bpFun (S u+2*u*C u) u := by
  have H := (((hasDerivAt_id u).const_mul 2).mul (sinh_deriv u)).sub (cosh_deriv u)
  have he : 2*1*S u+2*u*C u-S u=S u+2*u*C u := by ring
  change HasDerivAt (fun x:ℝ=>2*x*S x-C x) (2*1*S u+2*u*C u-S u) u at H
  rw [he] at H
  exact H

theorem a_deriv (u:ℝ) : HasDerivAt aFun (S u*bFun u) u := by
  have H := ((hasDerivAt_id u).mul (((cosh_deriv u).pow 2).add_const 1)).sub
    (((sinh_deriv u).const_mul 2).mul (cosh_deriv u))
  have he : 1*(C u^2+1)+u*(2*(C u)^(2-1)*S u)-
      (2*C u*C u+2*S u*S u)=S u*bFun u := by
    unfold bFun
    norm_num
    nlinarith [Real.cosh_sq_sub_sinh_sq u]
  change HasDerivAt (fun x:ℝ=>x*(C x^2+1)-2*S x*C x)
    (1*(C u^2+1)+u*(2*(C u)^(2-1)*S u)-(2*C u*C u+2*S u*S u)) u at H
  rw [he] at H
  exact H

theorem g_cont : ContinuousOn gFun (Ici 0) := by
  unfold gFun
  exact (continuousOn_const.mul (Sratio_cont.continuousOn.log (fun t ht=>(Sratio_pos ht).ne'))).sub
    (cosh_cont.continuousOn.log (fun t ht=>(Cpos t).ne'))

def gDeriv (u:ℝ) : ℝ := 2*C u/S u-2/u-S u/C u

theorem g_deriv {u:ℝ} (hu:0<u) : HasDerivAt gFun (gDeriv u) u := by
  have hs := Sratio_pos hu.le
  have H := (((Sratio_deriv hu.ne').log hs.ne').const_mul 2).sub ((cosh_deriv u).log (Cpos u).ne')
  change HasDerivAt gFun (2*((C u*u-S u)/u^2/Sratio u)-S u/C u) u at H
  have he : 2*((C u*u-S u)/u^2/Sratio u)-S u/C u=gDeriv u := by
    rw [Sratio_eq hu.ne']
    unfold gDeriv
    rw [mul_div_assoc]
    field_simp [hu.ne',(Spos hu).ne',(Cpos u).ne']
    <;> ring
  rwa [he] at H

theorem g_deriv_eq {u:ℝ} (hu:0<u) : gDeriv u=aFun u/(u*S u*C u) := by
  unfold gDeriv aFun
  field_simp [hu.ne',(Spos hu).ne',(Cpos u).ne']
  nlinarith [Real.cosh_sq_sub_sinh_sq u]

theorem bp_cross : ∃ c,Crossing bpFun c := by
  have hC : Continuous bpFun := continuous_iff_continuousAt.mpr fun x=>(bp_deriv x).continuousAt
  have hM : StrictMonoOn bpFun (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) hC.continuousOn
    intro x hx
    rw [interior_Ici] at hx
    rw [(bp_deriv x).deriv]
    exact add_pos (Spos hx) (mul_pos (by exact mul_pos (by norm_num) (show 0<x from hx)) (Cpos x))
  have h0 : bpFun 0<0 := by norm_num [bpFun]
  have h2 : 0<bpFun 2 := by
    have H := Real.cosh_sub_sinh 2
    have E : Real.exp (-2)<1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
    have hS := Sgt (show (0:ℝ)<2 by norm_num)
    unfold bpFun
    linarith
  exact increasing_cross hC.continuousOn hM h0 ⟨2,by norm_num,h2⟩

theorem b_cross : ∃ c,Crossing bFun c := by
  obtain ⟨c,hc⟩ := bp_cross
  have hC : Continuous bFun := continuous_iff_continuousAt.mpr fun x=>(b_deriv x).continuousAt
  have h0 : bFun 0=0 := by norm_num [bFun]
  have h2 : 0<bFun 2 := by unfold bFun; linarith [SltC 2,Cpos 2]
  obtain ⟨r,hr,_⟩ := crossing_from_deriv hc.1 hC.continuousOn h0
    (fun t ht h=>by rw [(b_deriv t).deriv]; exact hc.2.2.1 t ht h)
    (fun t h=>by rw [(b_deriv t).deriv]; exact hc.2.2.2 t h)
    ⟨2,by norm_num,h2⟩
  exact ⟨r,hr⟩

theorem a_cross : ∃ c,Crossing aFun c := by
  obtain ⟨c,hc⟩ := b_cross
  have hC : Continuous aFun := continuous_iff_continuousAt.mpr fun x=>(a_deriv x).continuousAt
  have h0 : aFun 0=0 := by norm_num [aFun]
  have h3 : 0<aFun 3 := by
    have H := mul_lt_mul_of_pos_right (SltC 3) (Cpos 3)
    unfold aFun
    nlinarith [sq_nonneg (C 3)]
  obtain ⟨r,hr,_⟩ := crossing_from_deriv hc.1 hC.continuousOn h0
    (fun t ht h=>by rw [(a_deriv t).deriv]; exact mul_neg_of_pos_of_neg (Spos ht) (hc.2.2.1 t ht h))
    (fun t h=>by rw [(a_deriv t).deriv]; exact mul_pos (Spos (hc.1.trans h)) (hc.2.2.2 t h))
    ⟨3,by norm_num,h3⟩
  exact ⟨r,hr⟩

-- A linear lower growth bound beyond u=4, avoiding any asymptotic or
-- numerical claim about the root of g.
theorem g_eventual_pos : ∃ u:ℝ,0≤u∧0<gFun u := by
  have hM : StrictMonoOn (fun x:ℝ=>gFun x-x/2) (Ici 4) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) ((g_cont.mono (show Ici (4:ℝ)⊆Ici 0 from fun x hx=>by change 0≤x; have H : 4≤x := hx; linarith)).sub (continuous_id.div_const 2).continuousOn)
    intro x hx
    rw [interior_Ici] at hx
    change 4<x at hx
    have hp : 0<x := by linarith
    have H := (g_deriv hp).sub ((hasDerivAt_id x).div_const 2)
    have Hd : HasDerivAt (fun t:ℝ=>gFun t-t/2) (gDeriv x-1/2) x := by
      convert H using 1 <;> try rfl
    change 0<deriv (fun t:ℝ=>gFun t-t/2) x
    rw [Hd.deriv]
    have h1 : 1<C x/S x := (lt_div_iff₀ (Spos hp)).mpr (by simpa using SltC x)
    have h2 : S x/C x<1 := (div_lt_iff₀ (Cpos x)).mpr (by simpa using SltC x)
    have h3 : 2/x<1/2 := (div_lt_iff₀ hp).mpr (by linarith)
    unfold gDeriv
    rw [mul_div_assoc]
    norm_num
    linarith
  let u := 4+2*(|gFun 4|+1)
  have hu : 4<u := by unfold u; linarith [abs_nonneg (gFun 4)]
  have H := hM (show (4:ℝ)∈Ici 4 by simp) hu.le hu
  refine ⟨u,by linarith,?_⟩
  have hh := neg_abs_le (gFun 4)
  change gFun 4-4/2<gFun u-u/2 at H
  dsimp [u] at H
  linarith

theorem g_cross : ∃ c,Crossing gFun c := by
  obtain ⟨c,hc⟩ := a_cross
  have h0 : gFun 0=0 := by norm_num [gFun,Sratio_zero]
  obtain ⟨r,hr,_⟩ := crossing_from_deriv hc.1 g_cont h0
    (fun t ht h=>by rw [(g_deriv ht).deriv,g_deriv_eq ht]; exact div_neg_of_neg_of_pos (hc.2.2.1 t ht h) (by positivity [Spos ht,Cpos t]))
    (fun t h=>by
      have ht := hc.1.trans h
      rw [(g_deriv ht).deriv,g_deriv_eq ht]
      exact div_pos (hc.2.2.2 t h) (by positivity [Spos ht,Cpos t]))
    g_eventual_pos
  exact ⟨r,hr⟩

-- This is the expression used in the original power-series argument.
def sFun (u:ℝ) : ℝ := (S u)^2-u^2*C u

theorem g_log_ratio {u:ℝ} (hu:0<u) :
    gFun u=Real.log ((S u/u)^2/(C u)) := by
  unfold gFun
  rw [Sratio_eq hu.ne',Real.log_div (sq_pos_of_pos (div_pos (Spos hu) hu)).ne' (Cpos u).ne',Real.log_pow]
  push_cast
  ring

theorem g_neg_iff {u:ℝ} (hu:0<u) :
    gFun u<0 ↔ sFun u<0 := by
  rw [g_log_ratio hu,Real.log_neg_iff (div_pos (sq_pos_of_pos (div_pos (Spos hu) hu)) (Cpos u))]
  unfold sFun
  rw [div_lt_iff₀ (Cpos u),div_pow,div_lt_iff₀ (sq_pos_of_pos hu)]
  simpa [sub_neg,mul_comm]

theorem g_pos_iff {u:ℝ} (hu:0<u) :
    0<gFun u ↔ 0<sFun u := by
  rw [g_log_ratio hu,Real.log_pos_iff (div_nonneg (sq_nonneg _) (Cpos u).le)]
  unfold sFun
  rw [lt_div_iff₀ (Cpos u),div_pow,lt_div_iff₀ (sq_pos_of_pos hu)]
  simpa [sub_pos,mul_comm]

theorem s_cross : ∃ c,Crossing sFun c := by
  obtain ⟨c,hc⟩ := g_cross
  refine ⟨c,hc.1,?_,?_ ,?_⟩
  · rcases lt_trichotomy (sFun c) 0 with hl|he|hg
    · have H := (g_neg_iff hc.1).mpr hl
      linarith [hc.2.1]
    · exact he
    · have H := (g_pos_iff hc.1).mpr hg
      linarith [hc.2.1]
  · intro t ht h
    exact (g_neg_iff ht).mp (hc.2.2.1 t ht h)
  · intro t h
    exact (g_pos_iff (hc.1.trans h)).mp (hc.2.2.2 t h)

end Raissouli
