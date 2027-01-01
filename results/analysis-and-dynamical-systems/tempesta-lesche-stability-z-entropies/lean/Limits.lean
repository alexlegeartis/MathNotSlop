import LowGrowth
import Slope
import HighFailure
import Mathlib.Order.LiminfLimsup
namespace ZE
open Set Filter
open scoped BigOperators Topology

/-- Bounded real tail functions: strict inequality for the liminf
    is exactly an eventually uniform strict margin. -/
lemma tail_iff_liminf_gt (u:ℝ→ℝ) (c a b:ℝ)
    (hl:∀ᶠ x in atTop,a≤u x) (hu:∀ᶠ x in atTop,u x≤b) :
    c<liminf u atTop ↔ ∃ r:ℝ,c<r ∧ ∃ M:ℝ,0<M ∧ ∀ x:ℝ,M≤x → r≤u x:=by
  have Hlow:atTop.IsBoundedUnder (·≥·) u:=⟨a,hl⟩
  have Hup:atTop.IsBoundedUnder (·≤·) u:=⟨b,hu⟩
  constructor
  · intro h
    obtain ⟨r,hr,hrr⟩:=exists_between h
    have H:=eventually_lt_of_lt_liminf hrr Hlow
    obtain ⟨M,hM⟩:=eventually_atTop.1 H
    exact ⟨r,hr,max M 1,(by norm_num : (0:ℝ)<1).trans_le (le_max_right _ _),
      fun x hx=>(hM x ((le_max_left _ _).trans hx)).le⟩
  · rintro ⟨r,hr,M,hM,H⟩
    exact hr.trans_le (le_liminf_of_le Hup.isCoboundedUnder_flip
      ((eventually_ge_atTop M).mono (fun x hx=>H x hx)))

lemma ratio_dilate_range (G:GroupLog) {A x:ℝ} (hA:1<A) (hx:0<x) :
    1≤ratio G A x ∧ ratio G A x≤A:=by
  unfold ratio
  have hp:=h_pos G hx
  constructor
  · exact (le_div_iff₀ hp).mpr (by simpa using h_mono G hx.le (le_mul_of_one_le_left hx.le hA.le))
  · exact (div_le_iff₀ hp).mpr (h_scale_upper G hx.le hA.le)

theorem dilation_liminf (G:GroupLog) :
    Dilation G ↔ ∃ A:ℝ,1<A ∧ 1<liminf (ratio G A) atTop:=by
  constructor
  · rintro ⟨A,hA,r,hr,M,hM,H⟩
    refine ⟨A,hA,?_⟩
    apply (tail_iff_liminf_gt (ratio G A) 1 1 A
      ((eventually_gt_atTop 0).mono (fun x hx=>(ratio_dilate_range G hA hx).1))
      ((eventually_gt_atTop 0).mono (fun x hx=>(ratio_dilate_range G hA hx).2))).mpr
    exact ⟨r,hr,M,hM,fun x hx=>(le_div_iff₀ (h_pos G (hM.trans_le hx))).mpr (H x hx)⟩
  · rintro ⟨A,hA,H⟩
    obtain ⟨r,hr,M,hM,J⟩:=(tail_iff_liminf_gt (ratio G A) 1 1 A
      ((eventually_gt_atTop 0).mono (fun x hx=>(ratio_dilate_range G hA hx).1))
      ((eventually_gt_atTop 0).mono (fun x hx=>(ratio_dilate_range G hA hx).2))).mp H
    exact ⟨A,hA,r,hr,M,hM,fun x hx=>(le_div_iff₀ (h_pos G (hM.trans_le hx))).mp (J x hx)⟩

noncomputable def derivativeRatio (G:GroupLog) (x:ℝ):ℝ:=x*rightSlope G x/h G x
lemma derivative_ratio_range (G:GroupLog) {x:ℝ} (hx:0<x) :
    0≤derivativeRatio G x ∧ derivativeRatio G x≤1:=by
  have H:=secant_le_right G hx (show x<x+1 by linarith)
  have J:0≤(h G (x+1)-h G x)/(x+1-x):=div_nonneg
    (sub_nonneg.mpr (h_mono G hx.le (by linarith))) (by linarith)
  have U:=(h_concave G).leftDeriv_le_slope (show (0:ℝ)∈Ici 0 by norm_num)
    (show x∈Ici 0 from hx.le) hx (leftSlope_diff G hx)
  have U':rightSlope G x≤h G x/x:=(right_le_left G hx).trans (by simpa [slope,h_zero,div_eq_mul_inv,mul_comm] using U)
  unfold derivativeRatio
  exact ⟨div_nonneg (mul_nonneg hx.le (J.trans H)) (h_pos G hx).le,
    (div_le_one (h_pos G hx)).mpr (by linarith [(le_div_iff₀ hx).mp U'])⟩

theorem derivative_liminf (G:GroupLog) :
    DerivativeCriterion G ↔ 0<liminf (derivativeRatio G) atTop:=by
  have HH:=tail_iff_liminf_gt (derivativeRatio G) 0 0 1
    ((eventually_gt_atTop 0).mono (fun x hx=>(derivative_ratio_range G hx).1))
    ((eventually_gt_atTop 0).mono (fun x hx=>(derivative_ratio_range G hx).2))
  constructor
  · rintro ⟨c,hc,M,hM,H⟩
    exact HH.mpr ⟨c,hc,M,hM,fun x hx=>(le_div_iff₀ (h_pos G (hM.trans_le hx))).mpr (H x hx)⟩
  · intro H
    obtain ⟨c,hc,M,hM,J⟩:=HH.mp H
    exact ⟨c,hc,M,hM,fun x hx=>(le_div_iff₀ (h_pos G (hM.trans_le hx))).mp (J x hx)⟩

lemma omega_nonneg (G:GroupLog) {α t:ℝ} (ha0:0<α) (ha:α≠1) (ht:0≤t) :
    0≤omega G α t:=by
  let p:=uniform 2 (by omega)
  exact (chg_nonneg G α p p).trans (chg_le_omega G ha0 ha (W:=2) le_rfl p p (by simpa [tv_self] using ht))

/-- The actual dimension-uniform Lesche modulus tending to zero. -/
theorem stable_iff_modulus_limit (G:GroupLog) {α:ℝ} (ha0:0<α) (ha:α≠1) :
    Stable G α ↔ Tendsto (omega G α) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  rw [Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro H ε hε
    obtain ⟨δ,hδ,Hδ⟩:=H (ε/2) (by linarith)
    refine ⟨δ,hδ,?_⟩
    intro t ht hd
    have ht0:0<t:=ht
    rw [Real.dist_eq,sub_zero,abs_of_pos ht0] at hd
    have I:=omega_le G ht0.le (fun W hW p q hq=>(Hδ W hW p q (hq.trans hd.le)).le)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (omega_nonneg G ha0 ha ht0.le)]
    linarith
  · intro H ε hε
    obtain ⟨δ,hδ,Hδ⟩:=H ε hε
    let d:=δ/2
    have hd:0<d:=by positivity
    have I:=Hδ (show d∈Ioi 0 from hd) (show dist d 0<δ by rw [Real.dist_eq,sub_zero,abs_of_pos hd];unfold d;linarith)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (omega_nonneg G ha0 ha hd.le)] at I
    exact ⟨d,hd,fun W hW p q hq=>(chg_le_omega G ha0 ha hW p q hq).trans_lt I⟩

lemma uniform_Zmax (G:GroupLog) (α:ℝ) (W:ℕ) (hW:0<W) :
    Z G α (uniform W hW)=Zmax G α W:=by simp [Z,Zmax,uniform_power]
lemma pure_Zzero (G:GroupLog) {α:ℝ} (ha:0<α) (n:ℕ) :
    Z G α (spike n 1 zero_le_one le_rfl)=0:=by
  rw [Z,spike_power n zero_le_one le_rfl ha,Real.one_rpow,sub_self,Real.zero_rpow ha.ne',
    zero_mul,add_zero,G.one_zero,zero_div]

end ZE
