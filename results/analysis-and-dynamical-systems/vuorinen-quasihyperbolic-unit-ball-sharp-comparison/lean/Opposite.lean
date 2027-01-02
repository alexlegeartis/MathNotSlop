import Bounds
import Join
import Split
namespace QHyp
open Set
open scoped Topology
theorem opp_formula {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (ha1 : a<1) (hb1 : b<1) :
    k deltaB (-b) a = -Real.log ((1-a)*(1-b)) := by
  have hx : 0<deltaB (-b) := by simpa [deltaB,Real.norm_eq_abs,abs_of_nonneg hb] using sub_pos.mpr hb1
  have hy : 0<deltaB a := by simpa [deltaB,Real.norm_eq_abs,abs_of_nonneg ha] using sub_pos.mpr ha1
  have h0 : 0<deltaB (0:ℝ) := by simp [deltaB]
  have hx0 : k deltaB (-b) 0=jB 0 (-b) := by rw [←k_symm (ball_path h0 hx),radial hx]
  have hy0 : k deltaB 0 a=jB 0 a := radial hy
  have hJ (z : ℝ) (hz : 0<deltaB z) : jB 0 z=Real.log (1/(1-‖z‖)) := by
    unfold jB deltaB
    simp only [norm_zero,sub_zero,zero_sub,norm_neg]
    rw [min_eq_right (by linarith [norm_nonneg z])]
    congr 1
    have hN : 1-‖z‖≠0 := hz.ne'
    field_simp [hN] <;> ring
  rw [hJ (-b) hx,Real.norm_eq_abs,abs_neg,abs_of_nonneg hb,Real.log_div one_ne_zero (sub_ne_zero.mpr (ne_of_gt hb1)),Real.log_one,zero_sub] at hx0
  rw [hJ a hy,Real.norm_eq_abs,abs_of_nonneg ha,Real.log_div one_ne_zero (sub_ne_zero.mpr (ne_of_gt ha1)),Real.log_one,zero_sub] at hy0
  have hprod : k deltaB (-b) 0+k deltaB 0 a = -Real.log ((1-a)*(1-b)) := by
    rw [hx0,hy0,Real.log_mul (sub_ne_zero.mpr (ne_of_gt ha1)) (sub_ne_zero.mpr (ne_of_gt hb1))]
    ring
  apply le_antisymm ((k_triangle (ball_path hx h0) (ball_path h0 hy) deltaB_cont).trans_eq hprod)
  apply le_k (ball_path hx hy)
  intro p
  have hmem : (0:ℝ)∈Icc (p.γ 0) (p.γ p.T) := by
    rw [p.start,p.finish]; exact ⟨by linarith,ha⟩
  obtain ⟨s,hs,hz⟩ := intermediate_value_Icc p.hT p.lip.continuousOn hmem
  have H := split_cost p hs deltaB_cont
  rw [hz,hprod] at H; exact H
theorem m_ge_j {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (hx : 0<deltaB x) (hy : 0<deltaB y) :
    jB x y≤mB x y := by
  let t := tRatio x y
  have ht : 0≤t := t_nonneg x y hx hy
  have h : 0<1+t := by positivity
  rw [j_eq x y hx hy,mB,show 2*Real.log (1+tRatio x y)=Real.log ((1+tRatio x y)^2) by simp [Real.log_pow]]
  change Real.log (1+2*t)≤Real.log ((1+t)^2)
  exact Real.strictMonoOn_log.monotoneOn (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity))
    (by change 1+2*t≤(1+t)^2; nlinarith)
theorem opp_compare {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (hab : b≤a) (ha1 : a<1) :
    k deltaB (-b) a ≤ mB (-b) a := by
  have hb1 := hab.trans_lt ha1
  let d := 1-a
  let e := 1-b
  have hd : 0<d := by dsimp [d]; linarith
  have he : d≤e := by dsimp [d,e]; linarith
  have he1 : e≤1 := by dsimp [e]; linarith
  have hd1 := he.trans he1
  have he0 := hd.trans_le he
  have h : 0<2+d-e := by linarith
  have hm : 1+tRatio (-b) a=(2+d-e)/(2*d) := by
    unfold tRatio deltaB
    simp only [Real.norm_eq_abs,abs_neg,abs_of_nonneg ha,abs_of_nonneg hb]
    have hs : -b-a≤0 := by linarith
    rw [abs_of_nonpos hs,min_eq_right (by linarith)]
    change 1+-(-b-a)/(2*d)=(2+d-e)/(2*d)
    dsimp [d,e] at *
    field_simp [hd.ne'] <;> ring
  have hpoly : 4*d≤e*(2+d-e)^2 := by
    have H1 : 0≤e-d := sub_nonneg.mpr he
    have H2 : 0≤e^2-(4+d)*e+4 := by
      have A := mul_nonneg (sub_nonneg.mpr he1) (show 0≤4-e by linarith)
      have B := mul_nonneg (sub_nonneg.mpr hd1) he0.le
      nlinarith
    have := mul_nonneg H1 H2
    nlinarith
  have hden : 0<d*e := mul_pos hd he0
  have hlog : 0<(2+d-e)/(2*d) := by positivity
  rw [opp_formula ha hb ha1 hb1,mB,hm,show 2*Real.log ((2+d-e)/(2*d))=Real.log (((2+d-e)/(2*d))^2) by simp [Real.log_pow]]
  change -Real.log (d*e)≤Real.log (((2+d-e)/(2*d))^2)
  rw [←Real.log_inv]
  apply Real.strictMonoOn_log.monotoneOn (mem_Ioi.mpr (inv_pos.mpr hden)) (mem_Ioi.mpr (by positivity))
  rw [←one_div,div_pow,div_le_div_iff₀ hden (by positivity : 0<(2*d)^2)]
  nlinarith [mul_le_mul_of_nonneg_left hpoly hd.le]
end QHyp
