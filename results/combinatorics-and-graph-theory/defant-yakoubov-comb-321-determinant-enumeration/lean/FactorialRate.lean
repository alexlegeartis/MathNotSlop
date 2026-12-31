import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace DY
open Filter Topology
noncomputable section

/-- Elementary logarithmic factorial error; this avoids assuming
Stirling's theorem in the formal growth proof. -/
def factErr (n:ℕ) : ℝ :=
  Real.log (n.factorial:ℝ)-(n:ℝ)*Real.log (n:ℝ)+(n:ℝ)

def factErrRatio (n:ℕ) : ℝ := factErr n/(n:ℝ)

theorem log_step_bounds (x:ℝ) (hx:0<x) :
    0≤1-x*(Real.log (x+1)-Real.log x) ∧
    1-x*(Real.log (x+1)-Real.log x)≤Real.log (x+1)-Real.log x := by
  let y:ℝ:=(x+1)/x
  have hy:0<y:=div_pos (by linarith) hx
  have hlog:Real.log y=Real.log (x+1)-Real.log x:=Real.log_div (by positivity) hx.ne'
  have hu:=Real.log_le_sub_one_of_pos hy
  have hl:=Real.one_sub_inv_le_log_of_pos hy
  rw [hlog] at hu hl
  have he:y-1=1/x:=by
    unfold y
    field_simp
    ring
  have he':1-y⁻¹=1/(x+1):=by
    unfold y
    rw [inv_div]
    field_simp
    ring
  rw [he] at hu
  rw [he'] at hl
  have h1:=mul_le_mul_of_nonneg_left hu hx.le
  have h2:=mul_le_mul_of_nonneg_left hl (show 0≤x+1 by linarith)
  have he1:x*(1/x)=1:=by field_simp
  have he2:(x+1)*(1/(x+1))=1:=by field_simp
  rw [he1] at h1
  rw [he2] at h2
  constructor <;> nlinarith

theorem factErr_step (n:ℕ) (hn:0<n) :
    factErr (n+1)-factErr n=1-(n:ℝ)*(Real.log ((n:ℝ)+1)-Real.log (n:ℝ)) := by
  unfold factErr
  rw [Nat.factorial_succ]
  push_cast
  rw [Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_ne_zero n))]
  ring

theorem factErr_bounds (n:ℕ) : 0≤factErr n ∧ factErr n≤1+Real.log (n:ℝ) := by
  induction n with
  | zero => norm_num [factErr]
  | succ n ih =>
    by_cases hn:n=0
    · subst n
      norm_num [factErr]
    · have hp:0<n:=Nat.pos_of_ne_zero hn
      have hh:=log_step_bounds (n:ℝ) (by exact_mod_cast hp)
      have he:=factErr_step n hp
      push_cast
      constructor <;> linarith [ih.1,ih.2,hh.1,hh.2]

theorem factErr_tends : Tendsto factErrRatio atTop (𝓝 0) := by
  have hlog:Tendsto (fun n:ℕ=>Real.log (n:ℝ)/(n:ℝ)) atTop (𝓝 0):=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hone:Tendsto (fun n:ℕ=>(1:ℝ)/(n:ℝ)) atTop (𝓝 0):=tendsto_one_div_atTop_nhds_zero_nat
  have hu:Tendsto (fun n:ℕ=>(1+Real.log (n:ℝ))/(n:ℝ)) atTop (𝓝 0):=by
    simpa only [add_div,zero_add] using hone.add hlog
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall (fun n=>div_nonneg (factErr_bounds n).1 (by positivity))
  · exact Eventually.of_forall (fun n=>div_le_div_of_nonneg_right (factErr_bounds n).2 (by positivity))

theorem mul_tends_atTop (a:ℕ) (ha:0<a) :
    Tendsto (fun m:ℕ=>a*m) atTop atTop := by
  apply tendsto_atTop_mono (f:=fun m:ℕ=>m) _ tendsto_id
  intro m
  have h:=Nat.mul_le_mul_right m ha
  simpa using h

/-- Exact factorial-to-binomial logarithmic identity, with all
three arguments positive. -/
theorem choose_log_rel (a b m:ℕ) (ha:0<a) (hb:0<b) (hm:0<m) :
    Real.log (((a+b)*m).choose (a*m):ℝ)=
      Real.log (((a+b)*m).factorial:ℝ)-Real.log ((a*m).factorial:ℝ)-
        Real.log ((b*m).factorial:ℝ) := by
  have hnm:a*m≤(a+b)*m:=Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hchoose:(((a+b)*m).choose (a*m))*((a*m).factorial)*((b*m).factorial)=((a+b)*m).factorial:=by
    simpa [Nat.add_mul] using Nat.choose_mul_factorial_mul_factorial hnm
  have hn:0<(((a+b)*m).choose (a*m):ℝ):=by exact_mod_cast Nat.choose_pos hnm
  have hfa:0<((a*m).factorial:ℝ):=by exact_mod_cast Nat.factorial_pos (a*m)
  have hfb:0<((b*m).factorial:ℝ):=by exact_mod_cast Nat.factorial_pos (b*m)
  have he:=congrArg (fun n:ℕ=>(n:ℝ)) hchoose
  push_cast at he
  have hlog:=congrArg Real.log he
  rw [Real.log_mul (mul_ne_zero hn.ne' hfa.ne') hfb.ne',Real.log_mul hn.ne' hfa.ne'] at hlog
  linarith

def binomRate (a b:ℕ) : ℝ :=
  ((a:ℝ)+b)*Real.log ((a:ℝ)+b) - (a:ℝ)*Real.log (a:ℝ) - (b:ℝ)*Real.log (b:ℝ)

theorem choose_log_expansion (a b m:ℕ) (ha:0<a) (hb:0<b) (hm:0<m) :
    Real.log (((a+b)*m).choose (a*m):ℝ)/(m:ℝ)=
      binomRate a b+((a:ℝ)+b)*factErrRatio ((a+b)*m)-
        (a:ℝ)*factErrRatio (a*m)-(b:ℝ)*factErrRatio (b*m) := by
  rw [choose_log_rel a b m ha hb hm]
  unfold binomRate factErrRatio factErr
  have ha':(a:ℝ)≠0:=by positivity
  have hb':(b:ℝ)≠0:=by positivity
  have hc':(a:ℝ)+(b:ℝ)≠0:=by positivity
  have hm':(m:ℝ)≠0:=by positivity
  push_cast
  rw [Real.log_mul hc' hm',Real.log_mul ha' hm',Real.log_mul hb' hm']
  field_simp
  ring

theorem choose_log_limit (a b:ℕ) (ha:0<a) (hb:0<b) :
    Tendsto (fun m:ℕ=>Real.log (((a+b)*m).choose (a*m):ℝ)/(m:ℝ))
      atTop (𝓝 (binomRate a b)) := by
  have hA:=factErr_tends.comp (mul_tends_atTop a ha)
  have hB:=factErr_tends.comp (mul_tends_atTop b hb)
  have hC:=factErr_tends.comp (mul_tends_atTop (a+b) (by omega))
  have hconst:Tendsto (fun _:ℕ=>binomRate a b) atTop (𝓝 (binomRate a b)):=tendsto_const_nhds
  have hT := ((hconst.add (hC.const_mul ((a:ℝ)+b))).sub
      (hA.const_mul (a:ℝ))).sub (hB.const_mul (b:ℝ))
  have he:Tendsto (fun m:ℕ=>binomRate a b+((a:ℝ)+b)*factErrRatio ((a+b)*m)-
      (a:ℝ)*factErrRatio (a*m)-(b:ℝ)*factErrRatio (b*m)) atTop (𝓝 (binomRate a b)):=by
    simpa using hT
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact (choose_log_expansion a b m ha hb hm).symm

end
end DY
