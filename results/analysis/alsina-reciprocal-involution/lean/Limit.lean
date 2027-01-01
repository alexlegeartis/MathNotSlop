import Semigroup
open Set Filter
open scoped Topology
noncomputable section
namespace Alsina
def M (f : ℝ→ℝ) (x y : ℝ) : ℝ :=
  (D f y x-D f y (z f x y))/y^2
def coef (f : ℝ→ℝ) (x : ℝ) : ℝ :=
  f x-x*deriv f x

lemma Sol.coef_pos {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f) {x : ℝ} (hx : 0<x) :
    0<coef f x := by unfold coef; nlinarith only [S.pos x hx,mul_neg_of_pos_of_neg hx (S.deriv_neg F hx)]

lemma Sol.z_ratio {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f) {x : ℝ} (hx : 0<x) :
    Tendsto (fun y => (x-z f x y)/y) R0 (𝓝 (-deriv f (f x))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,Hδ⟩ := diff_est (S.hasDeriv F (S.pos x hx)) (show 0<ε/2 by positivity)
  filter_upwards [ev_small hδ] with y hy
  have H := Hδ y (by simpa [abs_of_pos hy.1] using hy.2)
  rw [S.inv x hx,abs_of_pos hy.1] at H
  rw [Real.dist_eq]
  have HE : (x-z f x y)/y - -deriv f (f x) =
      -(f (f x+y)-x-deriv f (f x)*y)/y := by unfold z; field_simp [hy.1.ne']; ring
  rw [HE,abs_div,abs_neg,abs_of_pos hy.1]
  apply (div_lt_iff₀ hy.1).2
  exact H.trans_lt (by nlinarith only [mul_pos (show 0<ε/2 by positivity) hy.1])

lemma Sol.mixed_error {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f)
    {x a : ℝ} (hx : 0<x) (hg : HasDerivAt (deriv f) a x) :
    Tendsto (fun y => M f x y-a*((x-z f x y)/y)) R0 (𝓝 0) := by
  obtain ⟨A,B,hA,hB,HB⟩ := S.z_bounds S.locLip hx le_rfl
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let η := ε/(2*(1+B*(2*B+1)))
  have hη : 0<η := by positivity
  obtain ⟨δ,hδ,Hδ⟩ := diff_est hg hη
  filter_upwards [ev_small (lt_min zero_lt_one (div_pos hδ (by positivity : 0<1+B)))] with y hy
  have hy0 := hy.1
  have hy1 : y≤1 := hy.2.le.trans (min_le_left ..)
  have hyδ := (lt_div_iff₀ (by positivity : 0<1+B)).mp (hy.2.trans_le (min_le_right ..))
  have HZ := (HB x y le_rfl le_rfl hy0 hy1).2
  obtain ⟨w,hw,Hw⟩ := mixed_mvt S F (S.z_pos hx hy0) (S.z_lt hx hy0) hy0.le
  have Hw0 : |w-x|≤B*y := by rw [abs_of_nonpos (by linarith [hw.2] : w-x≤0)]; linarith [hw.1]
  have Hw1 : |w+y-x|≤(1+B)*y := by
    have H := abs_add_le (w-x) y
    rw [abs_of_pos hy0] at H
    rw [show w+y-x=w-x+y by ring]
    linarith
  have H0 := Hδ (w-x) (by nlinarith only [Hw0,hyδ,hy0])
  have H1 := Hδ (w+y-x) (by nlinarith only [Hw1,hyδ])
  rw [show x+(w-x)=w by ring] at H0
  rw [show x+(w+y-x)=w+y by ring] at H1
  have Hdiff : |deriv f (w+y)-deriv f w-a*y|≤η*(2*B+1)*y := by
    calc
      _ = |(deriv f (w+y)-deriv f x-a*(w+y-x))-(deriv f w-deriv f x-a*(w-x))| := by congr 1; ring
      _ ≤ |deriv f (w+y)-deriv f x-a*(w+y-x)|+|deriv f w-deriv f x-a*(w-x)| := by
        have HH := abs_add_le (deriv f (w+y)-deriv f x-a*(w+y-x)) (-(deriv f w-deriv f x-a*(w-x)))
        rw [abs_neg,←sub_eq_add_neg] at HH
        exact HH
      _ ≤ _ := by
        nlinarith only [H0,H1,mul_le_mul_of_nonneg_left Hw0 hη.le,mul_le_mul_of_nonneg_left Hw1 hη.le]
  have E : M f x y-a*((x-z f x y)/y)=
      (x-z f x y)*(deriv f (w+y)-deriv f w-a*y)/y^2 := by
    unfold M
    rw [Hw]
    field_simp
  rw [Real.dist_eq,sub_zero,E,abs_div,abs_mul,abs_of_nonneg (sq_nonneg y),
    abs_of_pos (sub_pos.mpr (S.z_lt hx hy0))]
  apply (div_lt_iff₀ (sq_pos_of_pos hy0)).2
  have Hmul := mul_le_mul_of_nonneg_left Hdiff (sub_nonneg.mpr (S.z_lt hx hy0).le)
  have Hmul' := mul_le_mul_of_nonneg_right HZ (show 0≤η*(2*B+1)*y by positivity)
  have Hη : η*(2*(1+B*(2*B+1)))=ε := by dsimp [η]; field_simp
  have Hε : η*B*(2*B+1)<ε := by
    nlinarith only [Hη,hη,mul_nonneg hB (show 0≤η*(2*B+1) by positivity)]
  have HP := mul_lt_mul_of_pos_right Hε (sq_pos_of_pos hy0)
  nlinarith only [Hmul,Hmul',HP]

lemma Sol.mixed_limit {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f)
    {x a : ℝ} (hx : 0<x) (hg : HasDerivAt (deriv f) a x) :
    Tendsto (M f x) R0 (𝓝 (a*(-deriv f (f x)))) := by
  have L := (S.mixed_error F hx hg).add ((S.z_ratio F hx).const_mul a)
  rw [zero_add] at L
  apply L.congr'
  exact Eventually.of_forall (fun y => by dsimp; ring)

lemma lip_abs {f : ℝ→ℝ} {a b C x y : ℝ}
    (HC : ∀ p q, a≤p→p≤q→q≤b→|f q-f p|≤C*(q-p))
    (hax : a≤x) (hxb : x≤b) (hay : a≤y) (hyb : y≤b) :
    |f y-f x|≤C*|y-x| := by
  rcases le_total x y with h|h
  · simpa [abs_of_nonneg (sub_nonneg.mpr h)] using HC x y hax h hyb
  · rw [abs_sub_comm (f y) (f x),abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact HC y x hay h hxb

def Rerr (f : ℝ→ℝ) (x y : ℝ) : ℝ :=
  (f (z f x y+y-d f y x)-f (z f x y+y)+deriv f x*d f y x)/y^2

lemma Sol.Rerr_limit {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f) {x : ℝ} (hx : 0<x) :
    Tendsto (Rerr f x) R0 (𝓝 0) := by
  obtain ⟨A,B,hA,hB,HB⟩ := S.z_bounds S.locLip hx le_rfl
  obtain ⟨K,hK,δ,hδ,HK⟩ := S.bigD F x hx
  let l := f (f x+1)
  have hl : 0<l := S.pos _ (by linarith [S.pos x hx])
  have hlx : l<x := by
    have H := S.strict (S.pos x hx) (show f x<f x+1 by linarith)
    simpa [l,S.inv x hx] using H
  obtain ⟨C,hC,HC⟩ := S.deriv_locLip F l (x+1) hl (by linarith)
  apply bound_zero (C:=C*(1+B)*K) (δ:=min 1 δ) (by positivity) (lt_min zero_lt_one hδ)
  intro y hy hyδ
  have hy1 := hyδ.le.trans (min_le_left ..)
  have hz := S.z_pos hx hy
  have hzx := S.z_lt hx hy
  have HZ := (HB x y le_rfl le_rfl hy hy1).2
  have Hd := S.d_pos hy hx
  have Hd' := S.d_lt hy hx.le
  let a := z f x y+y-d f y x
  let b := z f x y+y
  have hab : a<b := by dsimp [a,b]; linarith
  have hza : z f x y≤a := by dsimp [a]; linarith
  have ha := hz.trans_le hza
  have Hc : ContinuousOn f (Icc a b) := S.cont.mono (fun _ hw => ha.trans_le hw.1)
  obtain ⟨w,hw,Hw⟩ := exists_hasDerivAt_eq_slope f (deriv f) hab Hc
    (fun t ht => S.hasDeriv F (ha.trans ht.1))
  have HW := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp Hw
  have HB' : b-a=d f y x := by dsimp [a,b]; ring
  rw [HB'] at HW
  have hlz : l≤z f x y := S.anti _ _ (by linarith [S.pos x hx]) (by linarith)
  have hlw := hlz.trans (hza.trans hw.1.le)
  have hwx : w≤x+1 := by dsimp [b] at hw; linarith [hw.2]
  have Hgw := lip_abs HC hlx.le (by linarith : x≤x+1) hlw hwx
  have Hwa : |w-x|≤(1+B)*y := by
    apply abs_le.mpr
    constructor
    · nlinarith only [HZ,hza,hw.1,hy]
    · dsimp [b] at hw
      nlinarith only [hw.2,hzx,mul_nonneg hB hy.le]
  have E : Rerr f x y = (deriv f x-deriv f w)*d f y x/y^2 := by
    unfold Rerr
    change (f a-f b+deriv f x*d f y x)/y^2=_
    rw [show f a-f b= -(deriv f w*d f y x) by linarith [HW]]
    ring
  rw [E,abs_div,abs_mul,abs_of_pos Hd,abs_of_nonneg (sq_nonneg y),
    abs_sub_comm (deriv f x) (deriv f w)]
  apply (div_le_iff₀ (sq_pos_of_pos hy)).2
  have H1 := Hgw.trans (mul_le_mul_of_nonneg_left Hwa hC)
  have H2 := HK y hy (hyδ.trans_le (min_le_right ..))
  exact (mul_le_mul H1 H2 Hd.le (by positivity)).trans_eq (by ring)

lemma Sol.key_limit_error {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f) (hn : f 1=1) {x : ℝ} (hx : 0<x) :
    Tendsto (fun y => M f x y-coef f x*T f y 1) R0 (𝓝 0) := by
  have L1 := S.T_linear_error F hn (S.pos x hx)
  have L2 := (S.T_linear_error F hn hx).const_mul (deriv f x)
  have L := (L1.sub L2).add (S.Rerr_limit F hx)
  simp only [mul_zero,sub_zero,add_zero] at L
  apply L.congr'
  filter_upwards [ev_small zero_lt_one] with y hy
  unfold M T Rerr coef
  rw [S.key hx hy.1]
  ring

lemma Sol.T_limit {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f) (hn : f 1=1) :
    ∃ k : ℝ, 0≤k ∧ Tendsto (fun y => T f y 1) R0 (𝓝 k) := by
  obtain ⟨x,hx,a,ha⟩ := mono_dense (S.deriv_mono F) zero_lt_one (show (1:ℝ)<2 by norm_num)
  have hx' := zero_lt_one.trans hx.1
  let b := coef f x
  have hb : 0<b := S.coef_pos F hx'
  let k := (a*(-deriv f (f x)))/b
  have L := (S.mixed_limit F hx' ha).sub (S.key_limit_error F hn hx')
  rw [sub_zero] at L
  have L' := L.div_const b
  have H : Tendsto (fun y => T f y 1) R0 (𝓝 k) := by
    apply L'.congr'
    exact Eventually.of_forall (fun y => by change (M f x y-(M f x y-b*T f y 1))/b=T f y 1; field_simp; ring)
  refine ⟨k,?_,H⟩
  apply ge_of_tendsto H
  filter_upwards [ev_small zero_lt_one] with y hy
  exact div_nonneg (S.d_pos hy.1 zero_lt_one).le (sq_nonneg _)

lemma Sol.second_at_diff {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f) (hn : f 1=1)
    {k : ℝ} (hk : Tendsto (fun y => T f y 1) R0 (𝓝 k)) {x a : ℝ} (hx : 0<x)
    (H : HasDerivAt (deriv f) a x) :
    a = -k*deriv f x*(f x-x*deriv f x) := by
  have L1 := S.mixed_limit F hx H
  have L2 := (S.key_limit_error F hn hx).add (hk.const_mul (coef f x))
  rw [zero_add] at L2
  have L2' : Tendsto (M f x) R0 (𝓝 (coef f x*k)) := L2.congr' (Eventually.of_forall (fun y => by ring))
  have E := tendsto_nhds_unique L1 L2'
  have E' := congrArg (fun t : ℝ => deriv f x*t) E
  have Hinv := S.deriv_inv F hx
  unfold coef at E'
  nlinarith only [E',congrArg (fun t : ℝ => a*t) Hinv]
end Alsina
