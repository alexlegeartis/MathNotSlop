import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Real Set Filter
namespace Pickands

def g (γ s : ℝ) : ℝ := if γ=0 then s else (Real.exp (γ*s)-1)/γ

lemma g_zero (s : ℝ) : g 0 s=s := by simp [g]
lemma g_at_zero (γ : ℝ) : g γ 0=0 := by by_cases h:γ=0 <;> simp [g,h]

lemma g_pos (γ : ℝ) {s:ℝ} (hs:0<s) : 0<g γ s := by
  by_cases h:γ=0
  · simpa [g,h] using hs
  rw [g,if_neg h]
  rcases lt_or_gt_of_ne h with hn | hp
  · have he:Real.exp (γ*s)<1:=Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hn hs)
    exact div_pos_of_neg_of_neg (sub_neg.mpr he) hn
  · have he:1<Real.exp (γ*s):=Real.one_lt_exp_iff.mpr (mul_pos hp hs)
    exact div_pos (sub_pos.mpr he) hp

lemma g_shift (γ u v:ℝ) : g γ (u+v)-g γ u=Real.exp (γ*u)*g γ v := by
  by_cases h:γ=0
  · simp [g,h]
  · simp only [g,if_neg h,mul_add,Real.exp_add]
    field_simp [h]
    ring

lemma g_diff (γ u v:ℝ) : g γ v-g γ u=Real.exp (γ*u)*g γ (v-u) := by
  have he:u+(v-u)=v:=by ring
  simpa only [he] using g_shift γ u (v-u)

lemma g_strictMono (γ:ℝ) : StrictMono (g γ) := by
  intro u v huv
  apply sub_pos.mp
  rw [g_diff]
  exact mul_pos (Real.exp_pos _) (g_pos _ (sub_pos.mpr huv))

def L (a s:ℝ) : ℝ:=Real.log (1-Real.exp (-(a*s)))
def Remainder (s:ℝ):ℝ:=s+|Real.log s|

lemma L_nonpos {a s:ℝ} (ha:0<a) (hs:0<s) : L a s≤0 := by
  unfold L
  apply Real.log_nonpos
  · exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ha hs)))).le
  · linarith [Real.exp_pos (-(a*s))]

lemma log_g_pos {γ s:ℝ} (hγ:0<γ) (hs:0<s) :
    Real.log (g γ s)=γ*s-Real.log γ+L γ s := by
  have h1:0<1-Real.exp (-(γ*s)):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hγ hs)))
  have he:g γ s=Real.exp (γ*s)*(1-Real.exp (-(γ*s)))/γ:=by
    rw [g,if_neg hγ.ne',Real.exp_neg]
    field_simp [hγ.ne',(Real.exp_pos (γ*s)).ne'] <;> ring
  rw [he,Real.log_div (mul_pos (Real.exp_pos _) h1).ne' hγ.ne',
    Real.log_mul (Real.exp_pos _).ne' h1.ne',Real.log_exp,L]
  ring

lemma log_g_neg {γ s:ℝ} (hγ:γ<0) (hs:0<s) :
    Real.log (g γ s) = -Real.log |γ|+L |γ| s := by
  have ha:0< -γ:=neg_pos.mpr hγ
  have h1:0<1-Real.exp (-((-γ)*s)):=sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ha hs)))
  have he:g γ s=(1-Real.exp (-((-γ)*s)))/(-γ):=by
    rw [g,if_neg hγ.ne,neg_mul,neg_neg]
    field_simp [hγ.ne] <;> ring
  rw [he,Real.log_div h1.ne' ha.ne',abs_of_neg hγ,L]
  ring

lemma log_g_general {γ s:ℝ} (hγ:γ≠0) (hs:0<s) :
    Real.log (g γ s)=max γ 0*s-Real.log |γ|+L |γ| s := by
  rcases lt_or_gt_of_ne hγ with h | h
  · rw [max_eq_right h.le,zero_mul,zero_sub,log_g_neg h hs]
  · rw [max_eq_left h.le,abs_of_pos h,log_g_pos h hs]

lemma L_base_bound {s:ℝ} (hs:0<s) : |L 1 s|≤Remainder s := by
  have he:1+s≤Real.exp s:=by linarith [Real.add_one_le_exp s]
  have h1:0<1+s:=by linarith
  have h2:Real.exp (-s)≤(1+s)⁻¹:=by
    rw [Real.exp_neg]
    exact inv_anti₀ h1 he
  have h3:s/(1+s)≤1-Real.exp (-s):=by
    have heq:s/(1+s)=1-(1+s)⁻¹:=by field_simp [h1.ne']; ring
    linarith
  have h4:Real.log (s/(1+s))≤Real.log (1-Real.exp (-s)):=
    Real.log_le_log (div_pos hs h1) h3
  rw [Real.log_div hs.ne' h1.ne'] at h4
  have h5:Real.log (1+s)≤s:=by linarith [Real.log_le_sub_one_of_pos h1]
  rw [abs_of_nonpos (L_nonpos (by norm_num:0<(1:ℝ)) hs)]
  unfold L Remainder
  simp only [one_mul]
  linarith [neg_abs_le (Real.log s)]

lemma L_general_bound {a s:ℝ} (ha:0<a) (hs:0<s) :
    |L a s|≤a*s+|Real.log a|+|Real.log s| := by
  have hh:=L_base_bound (mul_pos ha hs)
  have he:L a s=L 1 (a*s):=by simp [L]
  rw [←he,Remainder,Real.log_mul ha.ne' hs.ne'] at hh
  exact hh.trans (by linarith [abs_add_le (Real.log a) (Real.log s)])

lemma L_uniform {a s:ℝ} (ha:1≤a) (hs:0<s) : |L a s|≤Remainder s := by
  have ha0:0<a:=by linarith
  have h1:Real.exp (-(a*s))≤Real.exp (-s):=Real.exp_le_exp.mpr (by nlinarith)
  have hl: L 1 s≤L a s:=by
    unfold L
    simp only [one_mul]
    exact Real.log_le_log (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs))) (by linarith)
  rw [abs_of_nonpos (L_nonpos ha0 hs)]
  exact (show -L a s≤|L 1 s| by rw [abs_of_nonpos (L_nonpos (by norm_num) hs)]; linarith).trans (L_base_bound hs)

lemma log_g_abs_bound (γ:ℝ) {s:ℝ} (hs:0<s) :
    |Real.log (g γ s)| ≤ 2 * |γ| * s + 2 * abs (Real.log (abs γ)) + |Real.log s| := by
  by_cases hγ:γ=0
  · simp [hγ,g]
  · have ha : 0 < |γ| :=abs_pos.mpr hγ
    have hh:=L_general_bound ha hs
    have hmax:0≤max γ 0:=le_max_right _ _
    have hmax' : max γ 0 ≤ |γ| :=max_le (le_abs_self _) (abs_nonneg _)
    rw [log_g_general hγ hs]
    calc
      _ ≤ abs (max γ 0*s-Real.log |γ|) + abs (L (abs γ) s):=abs_add_le _ _
      _ ≤ abs (max γ 0*s) + abs (Real.log (abs γ)) + abs (L (abs γ) s):=by
        have hh' := abs_sub_le (max γ 0*s) (0:ℝ) (Real.log |γ|)
        simp only [sub_zero,zero_sub,abs_neg] at hh'
        linarith
      _ ≤ _:=by
        rw [abs_of_nonneg (mul_nonneg hmax hs.le)]
        linarith [mul_le_mul_of_nonneg_right hmax' hs.le]

def h (x y:ℝ):ℝ := 2*Real.log |y-x|-Real.log x-Real.log y
def Kord (u v w:ℝ):ℝ := 2*Real.log (w-v)-Real.log (v-u)-Real.log (w-u)
def low (a b c:ℝ):ℝ:=min a (min b c)
def high (a b c:ℝ):ℝ:=max a (max b c)
def mid (a b c:ℝ):ℝ:=a+b+c-low a b c-high a b c
def K (a b c:ℝ):ℝ:=Kord (low a b c) (mid a b c) (high a b c)

lemma h_symm (a b:ℝ):h a b=h b a:=by unfold h; rw [abs_sub_comm b a]; ring
lemma K_swap12 (a b c:ℝ):K a b c=K b a c:=by
  simp [K,low,high,mid,min_left_comm,max_left_comm,add_comm]
lemma K_swap23 (a b c:ℝ):K a b c=K a c b:=by
  simp [K,low,high,mid,min_comm,max_comm,add_right_comm]

lemma low_ord {u v w:ℝ} (huv:u≤v) (hvw:v≤w) : low u v w=u:=by simp [low,min_eq_left huv,min_eq_left hvw]
lemma high_ord {u v w:ℝ} (huv:u≤v) (hvw:v≤w) : high u v w=w:=by
  simp [high,max_eq_right hvw,max_eq_right (huv.trans hvw)]
lemma mid_ord {u v w:ℝ} (huv:u≤v) (hvw:v≤w):mid u v w=v:=by
  rw [mid,low_ord huv hvw,high_ord huv hvw]; ring
lemma K_ord {u v w:ℝ} (huv:u≤v) (hvw:v≤w):K u v w=Kord u v w:=by rw [K,low_ord huv hvw,mid_ord huv hvw,high_ord huv hvw]

lemma K_ratio {u v w:ℝ} (huv:u<v) (hvw:v<w) :
    Kord u v w=2*Real.log ((w-v)/(v-u))-Real.log ((w-u)/(v-u)):=by
  rw [Real.log_div (sub_ne_zero.mpr hvw.ne') (sub_ne_zero.mpr huv.ne'),
    Real.log_div (sub_ne_zero.mpr (huv.trans hvw).ne') (sub_ne_zero.mpr huv.ne')]
  unfold Kord; ring

lemma Kord_eq_h {u v w:ℝ} (huv:u<v) (hvw:v<w) : Kord u v w=h (v-u) (w-u) := by
  unfold Kord h
  rw [show w-u-(v-u)=w-v by ring,abs_of_pos (sub_pos.mpr hvw)]

lemma h_scale {c x y:ℝ} (hc:0<c) (hx:0<x) (hxy:x<y) : h (c*x) (c*y)=h x y := by
  have hy:0<y:=hx.trans hxy
  rw [h,h,←mul_sub,abs_mul,abs_of_pos hc,Real.log_mul hc.ne' (abs_pos.mpr (sub_ne_zero.mpr hxy.ne')).ne',
    Real.log_mul hc.ne' hx.ne',Real.log_mul hc.ne' hy.ne']
  ring

lemma log_diff {γ u v:ℝ} (huv:u<v) :
    Real.log (g γ v-g γ u)=γ*u+Real.log (g γ (v-u)):=by
  rw [g_diff,Real.log_mul (Real.exp_pos _).ne' (g_pos _ (sub_pos.mpr huv)).ne',Real.log_exp]

lemma h_exp {γ u v:ℝ} (huv:u<v) :
    h (g γ u) (g γ v)=2*(γ*u+Real.log (g γ (v-u)))-Real.log (g γ u)-Real.log (g γ v):=by
  rw [h,abs_of_pos (sub_pos.mpr (g_strictMono γ huv)),log_diff huv]

lemma K_exp_excess {γ u v w:ℝ} (huv:u<v) (hvw:v<w) :
    K (g γ u) (g γ v) (g γ w)=h (g γ (v-u)) (g γ (w-u)):=by
  rw [K_ord (g_strictMono γ huv).le (g_strictMono γ hvw).le,
    Kord_eq_h (g_strictMono γ huv) (g_strictMono γ hvw),g_diff,g_diff]
  exact h_scale (Real.exp_pos _) (g_pos _ (sub_pos.mpr huv)) (g_strictMono γ (sub_lt_sub_right hvw u))

lemma h_pos_identity {γ u v:ℝ} (hγ:0<γ) (hu:0<u) (huv:u<v) :
    h (g γ u) (g γ v)=γ*(v-u)+2*L γ (v-u)-L γ u-L γ v:=by
  rw [h_exp huv,log_g_pos hγ (sub_pos.mpr huv),log_g_pos hγ hu,log_g_pos hγ (hu.trans huv)]
  ring

lemma K_pos_identity {γ u v w:ℝ} (hγ:0<γ) (huv:u<v) (hvw:v<w) :
    K (g γ u) (g γ v) (g γ w)=γ*(w-v)+2*L γ (w-v)-L γ (v-u)-L γ (w-u):=by
  rw [K_exp_excess huv hvw,h_pos_identity hγ (sub_pos.mpr huv) (sub_lt_sub_right hvw u),
    show w-u-(v-u)=w-v by ring]

lemma h_uniform_error {γ u v:ℝ} (hγ:1≤γ) (hu:0<u) (huv:u<v) :
    |h (g γ u) (g γ v)-γ*(v-u)|≤2*Remainder (v-u)+Remainder u+Remainder v:=by
  rw [h_pos_identity (by linarith) hu huv,show γ*(v-u)+2*L γ (v-u)-L γ u-L γ v-γ*(v-u)
    =2*L γ (v-u)-L γ u-L γ v by ring]
  have h1:=L_uniform hγ (sub_pos.mpr huv)
  have h2:=L_uniform hγ hu
  have h3:=L_uniform hγ (hu.trans huv)
  calc
    _ ≤ |2*L γ (v-u)-L γ u|+|L γ v|:=by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (2*L γ (v-u)-L γ u) (-L γ v)
    _ ≤ |2*L γ (v-u)|+|L γ u|+|L γ v|:=by
      have hh:=abs_add_le (2*L γ (v-u)) (-L γ u)
      simp only [←sub_eq_add_neg,abs_neg] at hh
      linarith
    _ ≤ _:=by rw [abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]; linarith

lemma K_uniform_error {γ u v w:ℝ} (hγ:1≤γ) (huv:u<v) (hvw:v<w):
    |K (g γ u) (g γ v) (g γ w)-γ*(w-v)|≤
      2*Remainder (w-v)+Remainder (v-u)+Remainder (w-u):=by
  rw [K_exp_excess huv hvw,←show w-u-(v-u)=w-v by ring]
  exact h_uniform_error hγ (sub_pos.mpr huv) (sub_lt_sub_right hvw u)

lemma h_split {x y:ℝ} (hx:0<x) (hxy:x<y) :
    h x y=Real.log (y/x)+2*Real.log (1-x/y):=by
  have hy:0<y:=hx.trans hxy
  have hh:0<1-x/y:=sub_pos.mpr ((div_lt_one hy).mpr hxy)
  have he:y-x=y*(1-x/y):=by field_simp [hy.ne'] <;> ring
  rw [h,abs_of_pos (sub_pos.mpr hxy),he,Real.log_mul hy.ne' hh.ne',Real.log_div hy.ne' hx.ne']
  ring

lemma h_strict_second {x y z:ℝ} (hx:0<x) (hxy:x<y) (hyz:y<z) : h x y<h x z:=by
  have hy:=hx.trans hxy
  have hz:=hy.trans hyz
  rw [h_split hx hxy,h_split hx (hxy.trans hyz)]
  have h1:=Real.log_lt_log (div_pos hy hx) ((div_lt_div_iff_of_pos_right hx).mpr hyz)
  have h2:Real.log (1-x/y)≤Real.log (1-x/z):=
    Real.log_le_log (sub_pos.mpr ((div_lt_one hy).mpr hxy))
      (by have hh:=div_le_div_of_nonneg_left hx.le hy hyz.le; linarith)
  linarith

#print axioms h_uniform_error
#print axioms K_uniform_error
#print axioms K_exp_excess
#print axioms h_strict_second
end Pickands
