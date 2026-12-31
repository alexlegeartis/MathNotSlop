import Positive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
open scoped BigOperators ENNReal Topology Matrix ContDiff
open MeasureTheory Filter Set Function Matrix Finset
namespace BS
noncomputable section
/-- Elementary differentiability gluing on two closed half-lines with
matching value and derivative at the joining point. -/
theorem join_deriv (f g f' g' : ℝ→ℝ) (c : ℝ)
    (hf : ∀u≤c,HasDerivAt f (f' u) u) (hg : ∀u≥c,HasDerivAt g (g' u) u)
    (hv : f c=g c) (hd : f' c=g' c) (u : ℝ) :
    HasDerivAt (fun t=>if t≤c then f t else g t) (if u≤c then f' u else g' u) u := by
  by_cases hu : u<c
  · rw [if_pos hu.le]
    apply (hf u hu.le).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hu] with t ht
    exact if_pos (show t≤c from ht.le)
  · by_cases huc : c<u
    · rw [if_neg huc.not_ge]
      apply (hg u huc.le).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds huc] with t ht
      exact if_neg (show ¬t≤c from ht.not_ge)
    · have he : u=c := le_antisymm (le_of_not_gt huc) (le_of_not_gt hu)
      subst u
      rw [if_pos le_rfl]
      have hleft : HasDerivWithinAt (fun t=>if t≤c then f t else g t) (f' c) (Iic c) c :=
        (hf c le_rfl).hasDerivWithinAt.congr_of_mem (fun t ht=>if_pos ht) (mem_Iic.mpr le_rfl)
      have hright : HasDerivWithinAt (fun t=>if t≤c then f t else g t) (g' c) (Ici c) c :=
        (hg c le_rfl).hasDerivWithinAt.congr_of_mem (fun t ht=>by
          by_cases h : t≤c
          · have he : t=c := le_antisymm h ht
            subst t; simpa using hv
          · exact if_neg h) (mem_Ici.mpr le_rfl)
      rw [← hd] at hright
      have hh := hleft.union hright
      rw [Iic_union_Ici] at hh
      exact hh.hasDerivAt (by simp)

def plateauG (u : ℝ) : ℝ := if u≤1 then u else 1+Real.arctan (u-1)
def plateauGp (u : ℝ) : ℝ := if u≤1 then 1 else 1/(1+(u-1)^2)
def plateauGpp (u : ℝ) : ℝ := if u≤1 then 0 else -2*(u-1)/(1+(u-1)^2)^2
theorem atan_branch_deriv (u : ℝ) :
    HasDerivAt (fun t=>1+Real.arctan (t-1)) (1/(1+(u-1)^2)) u := by
  simpa using (((Real.hasDerivAt_arctan (u-1)).comp u ((hasDerivAt_id u).sub_const 1)).const_add 1)
theorem inv_quad_deriv (u : ℝ) :
    HasDerivAt (fun t=>1/(1+(t-1)^2)) (-2*(u-1)/(1+(u-1)^2)^2) u := by
  have hh := (((hasDerivAt_id u).sub_const 1).pow 2).const_add 1
  have hn : 1+(u-1)^2≠0 := by positivity
  convert (hasDerivAt_const u (1:ℝ)).fun_div hh hn using 1 <;> try rfl
  simp only [Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,zero_mul,one_mul,mul_one,zero_sub]
  ring
theorem plateauG_deriv (u : ℝ) : HasDerivAt plateauG (plateauGp u) u := by
  exact join_deriv id (fun t=>1+Real.arctan (t-1)) (fun _=>1)
    (fun t=>1/(1+(t-1)^2)) 1 (fun t _=>hasDerivAt_id t) (fun t _=>atan_branch_deriv t)
    (by norm_num) (by norm_num) u
theorem plateauGp_deriv (u : ℝ) : HasDerivAt plateauGp (plateauGpp u) u := by
  exact join_deriv (fun _=>1) (fun t=>1/(1+(t-1)^2)) (fun _=>0)
    (fun t=>-2*(t-1)/(1+(t-1)^2)^2) 1 (fun t _=>hasDerivAt_const t 1) (fun t _=>inv_quad_deriv t)
    (by norm_num) (by norm_num) u
theorem plateauGpp_cont : Continuous plateauGpp := by
  have hf : Continuous (fun t : ℝ=>-2*(t-1)/(1+(t-1)^2)^2) := by
    apply Continuous.div
    · fun_prop
    · fun_prop
    · intro t; positivity
  have he : plateauGpp=(Iic (1:ℝ)).piecewise (fun _=>0) (fun t=>-2*(t-1)/(1+(t-1)^2)^2) := by
    funext x; simp [plateauGpp,Set.piecewise]
  rw [he]
  apply Continuous.piecewise
  · intro x hx
    have hex : x=1 := by simpa [frontier_Iic] using hx
    subst x; norm_num
  · exact continuous_const
  · exact hf
theorem plateauG_C2 : ContDiff ℝ 2 plateauG := by
  have hg : deriv plateauG=plateauGp := funext fun u=>(plateauG_deriv u).deriv
  have hgp : deriv plateauGp=plateauGpp := funext fun u=>(plateauGp_deriv u).deriv
  rw [show (2:ℕ∞ω)=1+1 by norm_num,contDiff_succ_iff_deriv,hg,contDiff_one_iff_deriv,hgp]
  exact ⟨fun u=>(plateauG_deriv u).differentiableAt,by simp,
    fun u=>(plateauGp_deriv u).differentiableAt,plateauGpp_cont⟩
theorem plateauGp_nonneg (u : ℝ) : 0≤plateauGp u := by unfold plateauGp; split <;> positivity
theorem plateauG_mono : Monotone plateauG :=
  monotone_of_hasDerivAt_nonneg plateauG_deriv plateauGp_nonneg
theorem plateauG_nonneg {u : ℝ} (hu : 0≤u) : 0≤plateauG u := by
  have hh := plateauG_mono hu
  simpa [plateauG] using hh
theorem plateauG_bound (u : ℝ) : plateauG u≤3 := by
  unfold plateauG
  split_ifs with h
  · linarith
  · have hh := Real.arctan_lt_pi_div_two (u-1)
    linarith [Real.pi_lt_four]
theorem plateauG_ge_one {u : ℝ} (hu : 1≤u) : 1≤plateauG u := by
  have h := plateauG_mono hu
  simpa [plateauG] using h
/-- An elementary integral-free inequality used for the nonincreasing ratio. -/
theorem arctan_ge_ratio (t : ℝ) (ht : 0≤t) : t/(1+t^2)≤Real.arctan t := by
  let f (z : ℝ) := Real.arctan z-z/(1+z^2)
  have hd : ∀z,HasDerivAt f (2*z^2/(1+z^2)^2) z := by
    intro z
    have hden : 1+z^2≠0 := by positivity
    have hh := (Real.hasDerivAt_arctan z).sub ((hasDerivAt_id z).fun_div (((hasDerivAt_id z).pow 2).const_add 1) hden)
    convert hh using 1 <;> try rfl
    simp only [Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,one_mul,mul_one]
    field_simp [hden] <;> ring
  have hm := monotone_of_hasDerivAt_nonneg hd (fun z=>by positivity) ht
  dsimp [f] at hm
  norm_num at hm
  linarith
def plateauA (u : ℝ) : ℝ := if u≤1 then 1 else (1+Real.arctan (u-1))/u
def plateauAp (u : ℝ) : ℝ := if u≤1 then 0 else
    ((1/(1+(u-1)^2))*u-(1+Real.arctan (u-1)))/u^2
theorem plateauA_deriv (u : ℝ) : HasDerivAt plateauA (plateauAp u) u := by
  apply join_deriv (fun _=>1) (fun t=>(1+Real.arctan (t-1))/t) (fun _=>0)
    (fun t=>((1/(1+(t-1)^2))*t-(1+Real.arctan (t-1)))/t^2) 1
  · intro u hu; exact hasDerivAt_const u 1
  · intro u hu
    have hn : u≠0 := by linarith
    simpa using (atan_branch_deriv u).fun_div (hasDerivAt_id u) hn
  · norm_num
  · norm_num
theorem plateauA_nonneg (u : ℝ) : 0≤plateauA u := by
  unfold plateauA
  split_ifs with h
  · norm_num
  · exact div_nonneg (by have := Real.arctan_nonneg.mpr (show 0≤u-1 by linarith); linarith) (by linarith)
theorem plateauAp_nonpos (u : ℝ) : plateauAp u≤0 := by
  unfold plateauAp
  split_ifs with h
  · norm_num
  · have ht : 0≤u-1 := by linarith
    have ha := arctan_ge_ratio (u-1) ht
    have hb : (1:ℝ)/(1+(u-1)^2)≤1 := (div_le_iff₀ (by positivity)).2 (by nlinarith [sq_nonneg (u-1)])
    have hid : (1/(1+(u-1)^2))*u=1/(1+(u-1)^2)+(u-1)/(1+(u-1)^2) := by ring
    rw [hid]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith only [ha,hb]) (sq_nonneg _)
theorem plateauA_times (u : ℝ) : plateauA u*u=plateauG u := by
  unfold plateauA plateauG
  split_ifs with h
  · ring
  · exact div_mul_cancel₀ _ (by linarith)
end
end BS
