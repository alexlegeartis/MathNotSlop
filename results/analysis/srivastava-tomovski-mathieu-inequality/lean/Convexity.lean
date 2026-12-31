import Asymptotic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace ST
open Set Filter
open scoped Topology BigOperators
noncomputable section

/-- Log-convexity on the literal positive Dirichlet series, using AM--GM
on its individually normalized summands. -/
theorem zeta_log_convex : ConvexOn ℝ (Ioi 1) (Real.log ∘ zeta) := by
  refine ⟨convex_Ioi _,?_⟩
  intro s hs t ht a b ha hb hab
  simp only [smul_eq_mul,Function.comp_apply]
  have hs' : 1<s := hs
  have ht' : 1<t := ht
  have hm : 1<a*s+b*t := by
    have h := (convex_Ioi (1:ℝ)) hs ht ha hb hab
    exact h
  have hzs := zeta_pos hs'
  have hzt := zeta_pos ht'
  have hzm := zeta_pos hm
  let L := (zeta s)^a*(zeta t)^b
  have hL : 0<L := mul_pos (Real.rpow_pos_of_pos hzs _) (Real.rpow_pos_of_pos hzt _)
  have he (n : ℕ) : zterm (a*s+b*t) n / L =
      (zterm s n/zeta s)^a*(zterm t n/zeta t)^b := by
    unfold zterm L
    rw [show -(a*s+b*t)=(-s)*a+(-t)*b by ring,Real.rpow_add (N_pos n),
      Real.rpow_mul (N_pos n).le,Real.rpow_mul (N_pos n).le,
      Real.div_rpow (Real.rpow_nonneg (N_pos n).le _) hzs.le,
      Real.div_rpow (Real.rpow_nonneg (N_pos n).le _) hzt.le]
    ring
  have hterm (n : ℕ) := Real.geom_mean_le_arith_mean2_weighted ha hb
    (div_nonneg (zterm_pos s n).le hzs.le) (div_nonneg (zterm_pos t n).le hzt.le) hab
  have hleft := (zterm_summable hm).div_const L
  have hright := (((zterm_summable hs').div_const (zeta s)).mul_left a).add
    (((zterm_summable ht').div_const (zeta t)).mul_left b)
  have hsum := Summable.tsum_le_tsum (fun n => (he n).le.trans (hterm n)) hleft hright
  rw [tsum_div_const,(((zterm_summable hs').div_const (zeta s)).mul_left a).tsum_add (((zterm_summable ht').div_const (zeta t)).mul_left b)] at hsum
  -- The two normalized masses equal one.
  change zeta (a*s+b*t)/L ≤
    (∑' n, a*(zterm s n/zeta s))+(∑' n, b*(zterm t n/zeta t)) at hsum
  rw [tsum_mul_left,tsum_mul_left,tsum_div_const,tsum_div_const] at hsum
  change zeta (a*s+b*t)/L ≤ a*(zeta s/zeta s)+b*(zeta t/zeta t) at hsum
  rw [div_self hzs.ne',div_self hzt.ne',mul_one,mul_one,hab] at hsum
  have hz : zeta (a*s+b*t)≤L := by
    simpa using (div_le_iff₀ hL).mp hsum
  calc
    Real.log (zeta (a*s+b*t)) ≤ Real.log L := (Real.log_le_log_iff hzm hL).2 hz
    _ = _ := by
      unfold L
      rw [Real.log_mul (Real.rpow_pos_of_pos hzs a).ne' (Real.rpow_pos_of_pos hzt b).ne',
        Real.log_rpow hzs,Real.log_rpow hzt]

theorem zeta_not_summable_one : ¬ Summable (zterm 1) := by
  intro h
  change Summable (fun n:ℕ => ((n:ℝ)+1)^(-(1:ℝ))) at h
  have hh : Summable (fun n:ℕ => (n:ℝ)^(-(1:ℝ))) :=
    (summable_nat_add_iff 1).1 (by simpa [zterm,N,Nat.cast_add] using h)
  have hp := Real.summable_nat_rpow.mp hh
  norm_num at hp

theorem zeta_at_one : Tendsto zeta (𝓝[>] 1) atTop := by
  have hdiv := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => (zterm_pos 1 n).le)).1 zeta_not_summable_one
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨n,hn⟩ := (hdiv.eventually (eventually_gt_atTop b)).exists
  have hcont : Continuous (fun t => ∑ i ∈ Finset.range n, zterm t i) :=
    continuous_finsetSum _ (fun i _=>zterm_cont i)
  have he : ∀ᶠ t in 𝓝[>] (1:ℝ), b<∑ i∈Finset.range n,zterm t i :=
    ((hcont.continuousAt (x:=1)).tendsto.eventually (Ioi_mem_nhds hn)).filter_mono nhdsWithin_le_nhds
  filter_upwards [he,self_mem_nhdsWithin] with t ht ht'
  exact ht.le.trans ((zterm_summable ht').sum_le_tsum _ (fun i _=>(zterm_pos t i).le))

theorem left_pos {μ : ℝ} (hμ : 0<μ) : 0<leftRatio μ := by
  unfold leftRatio
  exact div_pos (mul_pos (sq_pos_of_pos (Real.Gamma_pos_of_pos (by linarith))) (zeta_pos (by linarith)))
    (Real.rpow_pos_of_pos (mul_pos (by norm_num) (zeta_pos (by norm_num))) _)

theorem right_pos {μ : ℝ} (hμ : 0<μ) : 0<rightRatio μ := by
  unfold rightRatio
  exact div_pos (sq_pos_of_pos (Real.Gamma_pos_of_pos (by linarith))) (by positivity)

theorem left_one : leftRatio 1=1/2 := by
  unfold leftRatio
  norm_num [Real.Gamma_two]
  field_simp [(zeta_pos (s:=3) (by norm_num)).ne']

theorem right_one : rightRatio 1=1/2 := by norm_num [rightRatio,Real.Gamma_two]
theorem right_two : rightRatio 2=1 := by
  have h := Real.Gamma_nat_eq_factorial 2
  norm_num at h
  norm_num [rightRatio,h]

def Llog (μ : ℝ) : ℝ := Real.log (leftRatio μ)
def Rlog (μ : ℝ) : ℝ := Real.log (rightRatio μ)

theorem Llog_formula {μ : ℝ} (hμ : 0<μ) :
    Llog μ = 2*Real.log (Real.Gamma (1+μ))+Real.log (zeta (1+2*μ))-μ*Real.log (2*zeta 3) := by
  have hΓ := Real.Gamma_pos_of_pos (show 0<1+μ by linarith)
  have hz := zeta_pos (show 1<1+2*μ by linarith)
  have hc : 0<2*zeta 3 := mul_pos (by norm_num) (zeta_pos (by norm_num))
  unfold Llog leftRatio
  rw [Real.log_div (mul_pos (sq_pos_of_pos hΓ) hz).ne' (Real.rpow_pos_of_pos hc _).ne',
    Real.log_mul (sq_pos_of_pos hΓ).ne' hz.ne',Real.log_pow,Real.log_rpow hc]
  norm_num

theorem Rlog_formula {μ : ℝ} (hμ : 0<μ) :
    Rlog μ = 2*Real.log (Real.Gamma (1+μ))-Real.log 2-Real.log μ := by
  have hΓ := Real.Gamma_pos_of_pos (show 0<1+μ by linarith)
  unfold Rlog rightRatio
  rw [Real.log_div (sq_pos_of_pos hΓ).ne' (mul_pos (by norm_num) hμ).ne',Real.log_pow,
    Real.log_mul (by norm_num) hμ.ne']
  push_cast
  ring

/-- Ordinary convexity is enough: strict signs are forced by known endpoint
values, so no additional strict log-convexity theorem for Gamma is needed. -/
theorem Llog_convex : ConvexOn ℝ U Llog := by
  refine ⟨convex_Ioi _,?_⟩
  intro s hs t ht a b ha hb hab
  simp only [smul_eq_mul]
  have hm : 0<a*s+b*t := (convex_Ioi (0:ℝ)) hs ht ha hb hab
  rw [Llog_formula hm,Llog_formula hs,Llog_formula ht]
  have hs' : 0<s := hs
  have ht' : 0<t := ht
  have hΓ := Real.convexOn_log_Gamma.2 (show 1+s∈Ioi (0:ℝ) by change 0<1+s; linarith)
    (show 1+t∈Ioi (0:ℝ) by change 0<1+t; linarith) ha hb hab
  have hz := zeta_log_convex.2 (show 1+2*s∈Ioi (1:ℝ) by change 1<1+2*s; linarith)
    (show 1+2*t∈Ioi (1:ℝ) by change 1<1+2*t; linarith) ha hb hab
  simp only [smul_eq_mul,Function.comp_apply] at hΓ hz
  rw [show a*(1+s)+b*(1+t)=1+(a*s+b*t) by linarith [hab]] at hΓ
  rw [show a*(1+2*s)+b*(1+2*t)=1+2*(a*s+b*t) by linarith [hab]] at hz
  linarith [hΓ,hz]

theorem Rlog_convex : ConvexOn ℝ U Rlog := by
  refine ⟨convex_Ioi _,?_⟩
  intro s hs t ht a b ha hb hab
  simp only [smul_eq_mul]
  have hm : 0<a*s+b*t := (convex_Ioi (0:ℝ)) hs ht ha hb hab
  rw [Rlog_formula hm,Rlog_formula hs,Rlog_formula ht]
  have hs' : 0<s := hs
  have ht' : 0<t := ht
  have hΓ := Real.convexOn_log_Gamma.2 (show 1+s∈Ioi (0:ℝ) by change 0<1+s; linarith)
    (show 1+t∈Ioi (0:ℝ) by change 0<1+t; linarith) ha hb hab
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hs ht ha hb hab
  simp only [smul_eq_mul,Function.comp_apply] at hΓ hlog
  rw [show a*(1+s)+b*(1+t)=1+(a*s+b*t) by linarith [hab]] at hΓ
  linarith [hΓ,hlog,congrArg (fun z : ℝ => z*Real.log 2) hab]

end
end ST
