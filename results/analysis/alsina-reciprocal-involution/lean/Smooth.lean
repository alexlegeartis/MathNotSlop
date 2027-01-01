import Corner
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
open Set Filter
open scoped Topology
noncomputable section
namespace Alsina
lemma LocLip.contPos {f : ℝ→ℝ} (L : LocLip f) {x : ℝ} (hx : 0<x) : ContinuousAt f x := by
  obtain ⟨C,hC,HC⟩ := L (x/2) (x+1) (by positivity) (by linarith)
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  let δ := min (x/2) (min 1 (ε/(C+1)))
  have hd : 0<δ := lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  refine ⟨δ,hd,fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have Hx := abs_le.mp hy.le
  have ha : x/2≤y := by linarith [hy.trans_le (min_le_left ..),abs_lt.mp (hy.trans_le (min_le_left ..))]
  have hb : y≤x+1 := by linarith [abs_lt.mp (hy.trans_le ((min_le_right ..).trans (min_le_left ..)))]
  have Hbound : |f y-f x|≤C*|y-x| := by
    rcases le_total x y with h|h
    · simpa [abs_of_nonneg (sub_nonneg.mpr h)] using HC x y (by linarith) h hb
    · have H := HC y x ha h (by linarith)
      rw [abs_sub_comm (f y) (f x),abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
      exact H
  have H := (lt_div_iff₀ (by positivity : 0<C+1)).mp (hy.trans_le ((min_le_right ..).trans (min_le_right ..)))
  nlinarith only [H,Hbound,abs_nonneg (y-x)]

def BigD (f : ℝ→ℝ) : Prop :=
  ∀ c>0, ∃ C : ℝ, 0≤C ∧ ∃ δ>0, ∀ y, 0<y → y<δ → d f y c≤C*y^2

lemma hasDeriv_D {f : ℝ→ℝ} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f)
    {x y : ℝ} (hx : 0<x) (hy : 0≤y) :
    HasDerivAt (D f y) (deriv f (x+y)-deriv f x) x := by
  have H := (S.hasDeriv F (show 0<x+y by linarith)).comp x ((hasDerivAt_id x).add_const y)
  change HasDerivAt (fun t => f (t+y)-f t) _ _
  simpa [Function.comp_def,Pi.sub_def] using H.sub (S.hasDeriv F hx)

lemma mixed_mvt {f : ℝ→ℝ} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f)
    {x z y : ℝ} (hz : 0<z) (hzx : z<x) (hy : 0≤y) :
    ∃ w ∈ Ioo z x, D f y x-D f y z=(x-z)*(deriv f (w+y)-deriv f w) := by
  have Hc : ContinuousOn (D f y) (Icc z x) :=
    fun t ht => (hasDeriv_D S F (hz.trans_le ht.1) hy).continuousAt.continuousWithinAt
  obtain ⟨w,hw,H⟩ := exists_hasDerivAt_eq_slope (D f y)
    (fun t => deriv f (t+y)-deriv f t) hzx Hc
    (fun t ht => hasDeriv_D S F (hz.trans ht.1) hy)
  refine ⟨w,hw,?_⟩
  have HH := (eq_div_iff (sub_ne_zero.mpr hzx.ne')).mp H
  linarith [show (deriv f (w+y)-deriv f w)*(x-z)=(x-z)*(deriv f (w+y)-deriv f w) by ring]

lemma Sol.bigD {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f) : BigD f := by
  intro c hc
  have hfc := S.pos c hc
  obtain ⟨x,hx,g,hg⟩ := mono_dense (S.deriv_mono F) (show 0<f c/2 by positivity) (show f c/2<f c by linarith)
  have hx' : 0<x := (show 0<f c/2 by positivity).trans hx.1
  have hcx : c<f x := by
    have H := S.strict hx' hx.2
    simpa [S.inv c hc] using H
  obtain ⟨A,B,hA,hB,HB⟩ := S.z_bounds S.locLip hx' le_rfl
  obtain ⟨δ,hδ,Hδ⟩ := diff_bound hg
  let C := B*(|g|+1)*(2*B+1)
  have hC : 0≤C := by positivity
  refine ⟨C,hC,min 1 (δ/(1+B)),lt_min zero_lt_one (by positivity),fun y hy hyδ => ?_⟩
  have hy1 : y≤1 := hyδ.le.trans (min_le_left ..)
  have Hyδ : (1+B)*y<δ := by
    have H := (lt_div_iff₀ (by positivity : 0<1+B)).mp (hyδ.trans_le (min_le_right ..))
    linarith
  have HZ := (HB x y le_rfl le_rfl hy hy1).2
  obtain ⟨w,hw,HW⟩ := mixed_mvt S F (S.z_pos hx' hy) (S.z_lt hx' hy) hy.le
  have Hw : |w-x|≤B*y := by rw [abs_of_nonpos (by linarith [hw.2] : w-x≤0)]; linarith [hw.1]
  have Hwy : |w+y-x|≤(1+B)*y := by
    have H := abs_add_le (w-x) y
    rw [abs_of_pos hy] at H
    rw [show w+y-x=w-x+y by ring]
    linarith
  have hδ1 : |w-x|<δ := by nlinarith only [Hw,Hyδ,hy]
  have h0 := Hδ (w-x) hδ1
  have h1 := Hδ (w+y-x) (Hwy.trans_lt Hyδ)
  rw [show x+(w-x)=w by ring] at h0
  rw [show x+(w+y-x)=w+y by ring] at h1
  have Hd : deriv f (w+y)-deriv f w≤(|g|+1)*(2*B+1)*y := by
    have H := abs_add_le (deriv f (w+y)-deriv f x) (-(deriv f w-deriv f x))
    rw [abs_neg,show deriv f (w+y)-deriv f x + -(deriv f w-deriv f x)=deriv f (w+y)-deriv f w by ring] at H
    nlinarith only [le_abs_self (deriv f (w+y)-deriv f w),H,h0,h1,
      mul_le_mul_of_nonneg_left Hw (show 0≤|g|+1 by positivity),
      mul_le_mul_of_nonneg_left Hwy (show 0≤|g|+1 by positivity)]
  have Hmix := (S.d_mono hy hc.le hcx.le).trans (S.d_key_le hx' hy)
  rw [HW] at Hmix
  have Hprod := mul_le_mul_of_nonneg_left Hd (sub_nonneg.mpr (S.z_lt hx' hy).le)
  have Hprod' := mul_le_mul_of_nonneg_right HZ (show 0≤(|g|+1)*(2*B+1)*y by positivity)
  dsimp [C]
  nlinarith only [Hmix,Hprod,Hprod']
lemma D_mono {f : ℝ→ℝ} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f)
    {x z y : ℝ} (hz : 0<z) (hzx : z≤x) (hy : 0≤y) :
    D f y z≤D f y x := by
  rcases eq_or_lt_of_le hzx with rfl|h
  · rfl
  obtain ⟨w,hw,HW⟩ := mixed_mvt S F hz h hy
  have hW : 0<w := hz.trans hw.1
  have H := S.deriv_mono F hW (show w+y∈Ioi (0:ℝ) by simp; linarith) (by linarith)
  linarith [mul_nonneg (sub_nonneg.mpr hzx) (sub_nonneg.mpr H),HW]
lemma mixed_lower {f : ℝ→ℝ} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f)
    {x z y h : ℝ} (hz : 0<z) (hh : 0<h) (hhy : h≤y) (hgap : 2*h≤x-z) :
    h*(deriv f x-deriv f (x-h))≤D f y x-D f y z := by
  have hx : 0<x := by linarith
  have hz' : 0<z+h := by linarith
  have hx' : 0<x-h := by linarith
  have H1 := F.le_slope_of_hasDerivAt hx (show x+h∈Ioi (0:ℝ) by simp; linarith)
    (show x<x+h by linarith) (S.hasDeriv F hx)
  have H2 := F.slope_le_of_hasDerivAt hz hz' (show z<z+h by linarith) (S.hasDeriv F hz')
  rw [slope_def_field,show x+h-x=h by ring] at H1
  rw [slope_def_field,show z+h-z=h by ring] at H2
  have L := (le_div_iff₀ hh).mp H1
  have R := (div_le_iff₀ hh).mp H2
  have Hmono := S.deriv_mono F hz' hx' (by linarith : z+h≤x-h)
  have Htail := D_mono S F (x:=x+h) (z:=z+h) (y:=y-h) hz' (by linarith) (by linarith)
  unfold D at Htail ⊢
  rw [show x+h+(y-h)=x+y by ring,show z+h+(y-h)=z+y by ring] at Htail
  nlinarith only [L,R,Htail,mul_le_mul_of_nonneg_right Hmono hh.le]

lemma Sol.deriv_locLip {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f) : LocLip (deriv f) := by
  intro a b ha hab
  have hb := ha.trans_le hab
  obtain ⟨A,B,hA,hB,HZ⟩ := S.z_bounds S.locLip ha hab
  obtain ⟨C,hC,HC⟩ := S.key_upper ha hab
  obtain ⟨C1,hC1,δ1,hδ1,H1⟩ := S.bigD F (f a) (S.pos a ha)
  obtain ⟨C2,hC2,δ2,hδ2,H2⟩ := S.bigD F b hb
  let η := min 1 (min δ1 δ2)
  have hη : 0<η := lt_min zero_lt_one (lt_min hδ1 hδ2)
  let ell : ℝ := min (A/2) (1/2)
  have hell : 0<ell := lt_min (by positivity) (by norm_num)
  have hell1 : ell≤1/2 := min_le_right ..
  have hellA : ell≤A/2 := min_le_left ..
  let K := C1+C*C2
  have hK : 0≤K := by positivity
  let G := max (K/ell^2) ((deriv f b-deriv f a)/(ell*η))
  have hG : 0≤G := (by positivity : 0≤K/ell^2).trans (le_max_left ..)
  refine ⟨G,hG,fun p q hap hpq hqb => ?_⟩
  have hp := ha.trans_le hap
  have hq := hp.trans_le hpq
  have hmono := S.deriv_mono F hp hq hpq
  rw [abs_of_nonneg (sub_nonneg.mpr hmono)]
  by_cases hh : p=q
  · simp [hh]
  let r := q-p
  have hr : 0<r := sub_pos.mpr (lt_of_le_of_ne hpq hh)
  by_cases hsmall : r<ell*η
  · let y := r/ell
    have hy : 0<y := div_pos hr hell
    have hyη : y<η := (div_lt_iff₀ hell).2 (by simpa [mul_comm] using hsmall)
    have hy1 : y≤1 := hyη.le.trans (min_le_left ..)
    have hqA := hap.trans hpq
    have H := HC q y hqA hqb hy hy1
    have H' := HZ q y hqA hqb hy hy1
    have H1' := (S.d_mono hy (S.pos q hq).le (S.anti a q ha hqA)).trans
      (H1 y hy (hyη.trans_le ((min_le_right ..).trans (min_le_left ..))))
    have H2' := (S.d_mono hy hq.le hqb).trans
      (H2 y hy (hyη.trans_le ((min_le_right ..).trans (min_le_right ..))))
    have hLow := mixed_lower S F (S.z_pos hq hy) hr
      (show r≤y by
        dsimp [y]; apply (le_div_iff₀ hell).2
        nlinarith only [mul_le_mul_of_nonneg_left hell1 hr.le,hr])
      (show 2*r≤q-z f q y by
        have E : ell*y=r := by dsimp [y]; field_simp
        nlinarith only [H'.1,mul_le_mul_of_nonneg_right hellA hy.le,E])
    rw [show q-r=p by dsimp [r]; ring] at hLow
    have Hcombine : r*(deriv f q-deriv f p)≤K*y^2 := by
      dsimp [K]
      nlinarith only [H,hLow,H1',mul_le_mul_of_nonneg_left H2' hC]
    have He : K*y^2=(K/ell^2)*r^2 := by dsimp [y]; field_simp
    rw [He] at Hcombine
    have Hdiv : deriv f q-deriv f p≤(K/ell^2)*r := by
      apply le_of_mul_le_mul_left _ hr
      nlinarith only [Hcombine]
    exact Hdiv.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hr.le)
  · have Hbd : deriv f q-deriv f p≤deriv f b-deriv f a := by
      linarith [S.deriv_mono F ha hp hap,S.deriv_mono F hq hb hqb]
    have Hnn : 0≤deriv f b-deriv f a := sub_nonneg.mpr (S.deriv_mono F ha hb hab)
    have H0 := mul_le_mul_of_nonneg_left (le_of_not_gt hsmall) (div_nonneg Hnn (by positivity : 0≤ell*η))
    have E : ((deriv f b-deriv f a)/(ell*η))*(ell*η)=deriv f b-deriv f a := by field_simp
    rw [E] at H0
    exact Hbd.trans (H0.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hr.le))

lemma Sol.deriv_inv {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f) {x : ℝ} (hx : 0<x) :
    deriv f (f x)*deriv f x=1 := by
  have H := (S.hasDeriv F (S.pos x hx)).comp x (S.hasDeriv F hx)
  have E : f∘f =ᶠ[𝓝 x] id := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact S.inv t ht
  have H' := H.congr_of_eventuallyEq E.symm
  exact H'.unique (hasDerivAt_id x)
lemma Sol.deriv_one {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f) (hn : f 1=1) :
    deriv f 1= -1 := by
  have H := S.deriv_inv F zero_lt_one
  rw [hn] at H
  have H' := S.deriv_neg F zero_lt_one
  have K : (deriv f 1-1)*(deriv f 1+1)=0 := by nlinarith only [H]
  rcases mul_eq_zero.mp K with K|K <;> linarith
end Alsina
