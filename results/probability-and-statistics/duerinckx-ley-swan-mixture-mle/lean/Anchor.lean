import Core
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal Interval

namespace DLS
noncomputable section
set_option maxHeartbeats 1500000

def prim (F : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x in 0..t, F x
def box (F : ℝ → ℝ) (a b t : ℝ) : ℝ := ∫ s in a..b, F (t+s)
def wbox (F : ℝ → ℝ) (a b : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in a..b, w s * F (t+s)
lemma prim_deriv {F : ℝ → ℝ} (hc : Continuous F) (t : ℝ) : HasDerivAt (prim F) (F t) t := by
  apply intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
  · exact hc.stronglyMeasurable.stronglyMeasurableAtFilter
  · exact hc.continuousAt
lemma prim_cont {F : ℝ → ℝ} (hc : Continuous F) : Continuous (prim F) :=
  Differentiable.continuous (fun t => (prim_deriv hc t).differentiableAt : Differentiable ℝ (prim F))
lemma box_eq_prim {F : ℝ → ℝ} (hc : Continuous F) (a b t : ℝ) :
    box F a b t=prim F (t+b)-prim F (t+a) := by
  unfold box prim
  rw [intervalIntegral.integral_comp_add_left]
  have h := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ:=volume) 0 (a+t))
    (hc.intervalIntegrable (μ:=volume) (a+t) (b+t))
  rw [add_comm t b, add_comm t a]
  linarith
lemma box_deriv {F : ℝ → ℝ} (hc : Continuous F) (a b t : ℝ) :
    HasDerivAt (box F a b) (F (t+b)-F (t+a)) t := by
  have H (s : ℝ) : HasDerivAt (fun t => prim F (t+s)) (F (t+s)) t := by
    exact (((prim_deriv hc (t+s)).comp t ((hasDerivAt_id t).add (hasDerivAt_const t s))).congr_deriv (by ring))
  have e : box F a b = fun t => prim F (t+b)-prim F (t+a) := funext (box_eq_prim hc a b)
  rw [e]; exact (H b).sub (H a)
lemma box_cont {F : ℝ → ℝ} (hc : Continuous F) (a b : ℝ) : Continuous (box F a b) :=
  Differentiable.continuous (fun t => (box_deriv hc a b t).differentiableAt : Differentiable ℝ (box F a b))
lemma box_C2 {F : ℝ → ℝ} (hc : Continuous F) (hF : Differentiable ℝ F)
    (hD : Continuous (deriv F)) (a b : ℝ) : C2 (box F a b) := by
  have e : deriv (box F a b) = fun t => F (t+b)-F (t+a) := funext fun t => (box_deriv hc a b t).deriv
  have d2 (t : ℝ) : HasDerivAt (fun t => F (t+b)-F (t+a)) (deriv F (t+b)-deriv F (t+a)) t := by
    have H (s : ℝ) : HasDerivAt (fun t => F (t+s)) (deriv F (t+s)) t := by
      exact (((hF (t+s)).hasDerivAt.comp t ((hasDerivAt_id t).add (hasDerivAt_const t s))).congr_deriv (by ring))
    exact (H b).sub (H a)
  refine ⟨fun t => (box_deriv hc a b t).differentiableAt, ?_, ?_⟩
  · rw [e]; exact fun t => (d2 t).differentiableAt
  · rw [e, show deriv (fun t => F (t+b)-F (t+a)) = fun t => deriv F (t+b)-deriv F (t+a) from funext fun t => (d2 t).deriv]
    exact (hD.comp (continuous_id.add continuous_const)).sub (hD.comp (continuous_id.add continuous_const))
lemma box2_C2 {F : ℝ → ℝ} (hc : Continuous F) (a b c d : ℝ) : C2 (box (box F a b) c d) := by
  apply box_C2 (box_cont hc a b)
  · exact fun t => (box_deriv hc a b t).differentiableAt
  · rw [show deriv (box F a b) = fun t => F (t+b)-F (t+a) from funext fun t => (box_deriv hc a b t).deriv]
    exact (hc.comp (continuous_id.add continuous_const)).sub (hc.comp (continuous_id.add continuous_const))
lemma box_mono_bound {F : ℝ → ℝ} (hc : Continuous F) {a b : ℝ} (hab : a ≤ b) (t M : ℝ)
    (hM : ∀ s ∈ Icc a b, F (t+s) ≤ M) :
    box F a b t ≤ (b-a)*M := by
  unfold box
  have H := intervalIntegral.integral_mono_on (μ:=volume) hab ((hc.comp (continuous_const.add continuous_id)).intervalIntegrable a b)
    (continuous_const.intervalIntegrable a b) hM
  simpa [intervalIntegral.integral_const, smul_eq_mul] using H
lemma box_proper {F : ℝ → ℝ} (hc : Continuous F) (hp : ProperNeg F) {a b : ℝ} (hab : a<b) :
    ProperNeg (box F a b) := by
  intro c
  obtain ⟨R,hR,hT⟩ := hp (c/(b-a))
  let B := max |a| |b|
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (le_max_left _ _)
  refine ⟨R+B,by dsimp [B]; linarith,?_⟩
  intro t ht
  have h : ∀ s ∈ Icc a b, F (t+s) ≤ c/(b-a) := by
    intro s hs
    have hsb : |s| ≤ B := by rw [abs_le]; constructor
      <;> linarith [neg_abs_le a, le_abs_self b, le_max_left |a| |b|, le_max_right |a| |b|, hs.1, hs.2]
    have htri := abs_add_le (t+s) (-s)
    rw [show t+s + -s=t by ring, abs_neg] at htri
    exact hT _ (by linarith)
  have H := box_mono_bound hc hab.le t _ h
  have e : (b-a)*(c/(b-a))=c := by field_simp [sub_ne_zero.mpr hab.ne']
  linarith
lemma box_average_tail {F : ℝ → ℝ} (hc : Continuous F) (hp : ProperNeg F) :
    ∀ c S : ℝ, ∃ R : ℝ, S<R ∧ 0<R ∧ box F 0 R 0/R < c := by
  intro c S
  obtain ⟨M,hM⟩ := proper_bdd hc hp
  obtain ⟨T,hT,hA⟩ := hp (c-1)
  let R := max (max (S+1) (T+1)) (|T*(M-c+1)|+1)
  have hR : 0<R := by dsimp [R]; positivity
  have hTR : T<R := by dsimp [R]; linarith [le_max_right (S+1) (T+1), le_max_left (max (S+1) (T+1)) (|T*(M-c+1)|+1)]
  have hSR : S<R := by dsimp [R]; linarith [le_max_left (S+1) (T+1),le_max_left (max (S+1) (T+1)) (|T*(M-c+1)|+1)]
  have hRbig : T*(M-c+1) < R := by dsimp [R]; linarith [le_abs_self (T*(M-c+1)), le_max_right (max (S+1) (T+1)) (|T*(M-c+1)|+1)]
  refine ⟨R,hSR,hR,?_⟩
  have h1 := box_mono_bound hc hT.le 0 M (fun s hs => hM _)
  have h2 := box_mono_bound hc hTR.le 0 (c-1) (fun s hs => hA _ (by simp only [zero_add]; rw [abs_of_nonneg (by linarith [hs.1])]; exact hs.1))
  have h3 : box F 0 T 0 + box F T R 0 = box F 0 R 0 := by
    unfold box
    exact intervalIntegral.integral_add_adjacent_intervals ((hc.comp (continuous_const.add continuous_id)).intervalIntegrable 0 T)
      ((hc.comp (continuous_const.add continuous_id)).intervalIntegrable T R)
  rw [div_lt_iff₀ hR]
  nlinarith
lemma box_left_tail {F : ℝ → ℝ} (hc : Continuous F) (hp : ProperNeg F) :
    ∀ c S : ℝ, ∃ L : ℝ, S<L ∧ 0<L ∧ box F (-L) 0 0/L < c := by
  intro c S
  let G : ℝ → ℝ := fun x => F (-x)
  have hg : Continuous G := hc.comp continuous_neg
  have hpg : ProperNeg G := by
    intro c
    obtain ⟨R,hR,h⟩ := hp c
    exact ⟨R,hR,fun x hx => h (-x) (by rwa [abs_neg])⟩
  obtain ⟨L,hLS,hL,h⟩ := box_average_tail hg hpg c S
  have e : box G 0 L 0=box F (-L) 0 0 := by
    unfold box G
    simp only [zero_add]
    rw [intervalIntegral.integral_comp_neg]
    simp
  rw [e] at h
  exact ⟨L,hLS,hL,h⟩

def tri (F : ℝ → ℝ) (L R t : ℝ) : ℝ :=
  -box (prim F) (-L) 0 t / L + box (prim F) 0 R t / R
lemma tri_eq_wbox {F : ℝ → ℝ} (hc : Continuous F) {L R : ℝ} (hL : 0<L) (hR : 0<R) (t : ℝ) :
    tri F L R t =
    wbox F (-L) 0 (fun s => 1+s/L) t + wbox F 0 R (fun s => 1-s/R) t := by
  have hP (s : ℝ) : HasDerivAt (fun x => prim F (t+x)) (F (t+s)) s := by
    exact ((prim_deriv hc (t+s)).comp s ((hasDerivAt_const s t).add (hasDerivAt_id s))).congr_deriv (by ring)
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u:=fun s => 1+s/L) (v:=fun s => prim F (t+s)) (u':=fun _ => 1/L)
    (v':=fun s => F (t+s)) (a:=-L) (b:=0)
    ((continuous_const.add (continuous_id.div_const L)).continuousOn)
    (((prim_cont hc).comp (continuous_const.add continuous_id)).continuousOn)
    (fun s hs => ((hasDerivAt_const s (1:ℝ)).add ((hasDerivAt_id s).div_const L)).congr_deriv (by ring))
    (fun s hs => hP s) (continuous_const.intervalIntegrable _ _)
    ((hc.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u:=fun s => 1-s/R) (v:=fun s => prim F (t+s)) (u':=fun _ => -(1/R))
    (v':=fun s => F (t+s)) (a:=0) (b:=R)
    ((continuous_const.sub (continuous_id.div_const R)).continuousOn)
    (((prim_cont hc).comp (continuous_const.add continuous_id)).continuousOn)
    (fun s hs => ((hasDerivAt_const s (1:ℝ)).sub ((hasDerivAt_id s).div_const R)).congr_deriv (by ring))
    (fun s hs => hP s) (continuous_const.intervalIntegrable _ _)
    ((hc.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
  have eL : 1 + (-L)/L = 0 := by field_simp [hL.ne']; ring
  have eR : 1 - R/R = 0 := by field_simp [hR.ne']; ring
  rw [eL] at h1
  rw [eR] at h2
  rw [intervalIntegral.integral_const_mul] at h1 h2
  simp only [zero_div, add_zero, one_mul, zero_mul, sub_zero, zero_sub, tsub_zero] at h1 h2
  unfold tri wbox box
  rw [h1,h2]
  ring
lemma tri_deriv {F : ℝ → ℝ} (hc : Continuous F) (L R t : ℝ) :
    HasDerivAt (tri F L R) (-(box F (-L) 0 t)/L + box F 0 R t/R) t := by
  have h := (((box_deriv (prim_cont hc) (-L) 0 t).neg).div_const L).add
    ((box_deriv (prim_cont hc) 0 R t).div_const R)
  apply h.congr_deriv
  rw [box_eq_prim hc (-L) 0 t, box_eq_prim hc 0 R t]
lemma tri_C2 {F : ℝ → ℝ} (hc : Continuous F) (L R : ℝ) : C2 (tri F L R) := by
  have e : deriv (tri F L R) = fun t => -(box F (-L) 0 t)/L + box F 0 R t/R :=
    funext fun t => (tri_deriv hc L R t).deriv
  have d2 (t : ℝ) : HasDerivAt (fun t => -(box F (-L) 0 t)/L + box F 0 R t/R)
      (-(F (t+0)-F (t+(-L)))/L+(F (t+R)-F (t+0))/R) t :=
    (((box_deriv hc (-L) 0 t).neg).div_const L).add ((box_deriv hc 0 R t).div_const R)
  refine ⟨fun t => (tri_deriv hc L R t).differentiableAt, ?_, ?_⟩
  · rw [e]; exact fun t => (d2 t).differentiableAt
  · rw [e, show deriv (fun t => -(box F (-L) 0 t)/L + box F 0 R t/R) =
        fun t => -(F (t+0)-F (t+(-L)))/L+(F (t+R)-F (t+0))/R from funext fun t => (d2 t).deriv]
    exact (((hc.comp (continuous_id.add continuous_const)).sub (hc.comp (continuous_id.add continuous_const))).neg.div_const L).add
      (((hc.comp (continuous_id.add continuous_const)).sub (hc.comp (continuous_id.add continuous_const))).div_const R)
lemma tri_second {F : ℝ → ℝ} (hc : Continuous F) (L R t : ℝ) :
    deriv (deriv (tri F L R)) t =
      (F (t-L)-F t)/L+(F (t+R)-F t)/R := by
  rw [show deriv (tri F L R) = fun t => -(box F (-L) 0 t)/L + box F 0 R t/R from funext fun t => (tri_deriv hc L R t).deriv]
  have h : HasDerivAt (fun t => -(box F (-L) 0 t)/L + box F 0 R t/R) _ t :=
    (((box_deriv hc (-L) 0 t).neg).div_const L).add ((box_deriv hc 0 R t).div_const R)
  rw [h.deriv]
  simp [sub_eq_add_neg, neg_sub]
lemma tri_bdd {F : ℝ → ℝ} (hc : Continuous F) (hb : BddAboveFun F) {L R : ℝ}
    (hL : 0<L) (hR : 0<R) : BddAboveFun (tri F L R) := by
  obtain ⟨M,hM⟩ := hb
  refine ⟨(∫ s in (-L)..0, (1+s/L)*M)+(∫ s in 0..R, (1-s/R)*M),?_⟩
  intro t
  rw [tri_eq_wbox hc hL hR]
  unfold wbox
  apply add_le_add
  · apply intervalIntegral.integral_mono_on (by linarith)
      (((continuous_const.add (continuous_id.div_const L)).mul (hc.comp (continuous_const.add continuous_id))).intervalIntegrable _ _)
      (((continuous_const.add (continuous_id.div_const L)).mul continuous_const).intervalIntegrable _ _)
    intro s hs
    apply mul_le_mul_of_nonneg_left (hM _)
    change 0 ≤ 1+s/L
    rw [← div_self hL.ne', ← add_div]
    exact div_nonneg (by linarith [hs.1]) hL.le
  · apply intervalIntegral.integral_mono_on hR.le
      (((continuous_const.sub (continuous_id.div_const R)).mul (hc.comp (continuous_const.add continuous_id))).intervalIntegrable _ _)
      (((continuous_const.sub (continuous_id.div_const R)).mul continuous_const).intervalIntegrable _ _)
    intro s hs
    apply mul_le_mul_of_nonneg_left (hM _)
    change 0 ≤ 1-s/R
    rw [← div_self hR.ne', ← sub_div]
    exact div_nonneg (by linarith [hs.2]) hR.le

lemma symmetric_anchor {F : ℝ → ℝ} (hf : C2 F) (hp : ProperNeg F) (hm : MaxAt F 0) :
    ∃ L R ε : ℝ, 0<L ∧ 0<R ∧ 0<ε ∧
        StrictMaxAt (fun t => F t+ε*tri F L R t) 0 ∧
        deriv (deriv (fun t => F t+ε*tri F L R t)) 0 < 0 := by
  have hc := hf.1.continuous
  obtain ⟨T,hT,hgap⟩ := hp (F 0-1)
  obtain ⟨r,hr,hmin⟩ := isCompact_Icc.exists_isMinOn (show (Icc (-T) T).Nonempty from ⟨0,by constructor <;> linarith⟩) hc.continuousOn
  obtain ⟨S,hS,hsmall⟩ := hp (F r-1)
  let N := T+S+1
  have hN : 0<N := by dsimp [N]; positivity
  obtain ⟨L,hLN,hL,hleft⟩ := box_left_tail hc hp (box F 0 N 0/N) N
  obtain ⟨R',hR'N,hR',hright⟩ := box_average_tail hc hp (box F (-L) 0 0/L) N
  let H : ℝ → ℝ := fun R => box F 0 R 0/R
  have hH : ContinuousOn H (Icc N R') := by
    have e : (fun R => box F 0 R 0) = prim F := by
      funext R; unfold box prim; simp
    have e' : H = fun R => prim F R/R := funext fun R => congrArg (fun y => y/R) (congrFun e R)
    rw [e']
    apply (prim_cont hc).continuousOn.div continuousOn_id
    intro x hx; exact ne_of_gt (lt_of_lt_of_le hN hx.1)
  obtain ⟨R,hRmem,hRbal⟩ := intermediate_value_Icc' hR'N.le hH (show box F (-L) 0 0/L ∈ Icc (H R') (H N) from ⟨hright.le,hleft.le⟩)
  have hR : 0<R := lt_of_lt_of_le hN hRmem.1
  let V := tri F L R
  have hV := tri_C2 hc L R
  have hV0 : deriv V 0=0 := by
    rw [show deriv V 0 = -(box F (-L) 0 0)/L + box F 0 R 0/R from (tri_deriv hc L R 0).deriv]
    dsimp [H] at hRbal
    rw [hRbal, neg_div]; ring
  have hV2 (t : ℝ) (ht : t∈Ioo (-T) T) : deriv (deriv V) t<0 := by
    rw [show deriv (deriv V) t = (F (t-L)-F t)/L+(F (t+R)-F t)/R from tri_second hc L R t]
    have hfmin : F r ≤ F t := hmin ⟨ht.1.le,ht.2.le⟩
    have hlsmall : F (t-L) ≤ F r-1 := hsmall _ (by rw [abs_of_nonpos (by dsimp [N] at hLN; linarith [ht.2])]; dsimp [N] at hLN; linarith [ht.2])
    have hrsmall : F (t+R) ≤ F r-1 := hsmall _ (by rw [abs_of_nonneg (by dsimp [N] at hRmem; linarith [ht.1,hRmem.1])]; dsimp [N] at hRmem; linarith [ht.1,hRmem.1])
    exact add_neg (div_neg_of_neg_of_pos (by linarith) hL) (div_neg_of_neg_of_pos (by linarith) hR)
  have hF2 : deriv (deriv F) 0 ≤ 0 := by
    by_contra! h
    let W : ℝ → ℝ := fun t => -1*F t+1*(fun _ : ℝ => 0) t
    have zC : C2 (fun _ : ℝ => 0) := by
      refine ⟨differentiable_const _, ?_, ?_⟩ <;> simp [continuous_const]
    have hW : C2 W := C2_add hf zC (-1) 1
    have hW0 : deriv W 0=0 := by rw [show deriv W 0= (-1)*deriv F 0+1*deriv (fun _ : ℝ=>0) 0 from deriv_comb hf.1 zC.1 (-1) 1 0, max_deriv_zero hm]; simp
    have hW2 : deriv (deriv W) 0<0 := by
      rw [show deriv (deriv W) 0=(-1)*deriv (deriv F) 0+1*deriv (deriv (fun _ : ℝ=>0)) 0 from deriv2_comb hf zC (-1) 1 0]
      simp; linarith
    have hev : ∀ᶠ t : ℝ in 𝓝 0, deriv (deriv W) t<0 :=
      hW.2.2.continuousAt.eventually_lt continuousAt_const hW2
    rcases Metric.eventually_nhds_iff.mp hev with ⟨δ,hd,hδ⟩
    have h2 (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : deriv (deriv W) t<0 :=
      hδ (by rw [Real.dist_eq,sub_zero,abs_lt]; exact ht)
    have hbad := negative_second_strict hd hW hW0 h2 (δ/2) ⟨by linarith,by linarith⟩ (by linarith)
    dsimp [W] at hbad
    linarith [hm (δ/2)]
  obtain ⟨M,hM⟩ := tri_bdd hc (proper_bdd hc hp) hL hR
  let D := max 1 (M-V 0)
  have hD : 0<D := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let ε := 1/(2*D)
  have he : 0<ε := by positivity
  have heD : ε*D=1/2 := by dsimp [ε]; field_simp [hD.ne']
  refine ⟨L,R,ε,hL,hR,he,?_,?_⟩
  · intro t ht
    by_cases ht' : |t|<T
    · have h := negative_second_strict hT hV hV0 hV2 t (abs_lt.mp ht') ht
      nlinarith [hm t,mul_lt_mul_of_pos_left h he]
    · have h1 := hgap t (le_of_not_gt ht')
      have h2 : V t-V 0 ≤ D := by linarith [hM t,le_max_right 1 (M-V 0)]
      nlinarith [mul_le_mul_of_nonneg_left h2 he.le]
  · have H := hV2 0 ⟨by linarith,hT⟩
    have e : (fun t=>F t+ε*V t)=(fun t=>1*F t+ε*V t) := by funext t; ring
    rw [e,deriv2_comb hf hV 1 ε]
    nlinarith [mul_neg_of_pos_of_neg he H]

#print axioms symmetric_anchor
end
end DLS
