import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
namespace OSP.Kuperberg

noncomputable def M : ℝ := 227/40
noncomputable def L : ℝ := 261/100
noncomputable def gap : ℝ := 363/20000
noncomputable def k : ℝ := 19/250
noncomputable def D : ℝ := 23/200
noncomputable def δ : ℝ := 7/100

theorem constants : 0<L ∧ 0<M ∧ 0<gap ∧ M/16<2/L ∧
    2*gap/L+(gap/L)^2 < 7/500 ∧
    k*D/(1/2+D)>7/500 ∧
    ((k/(1/2+D))^2*(1-4*D^2))/(1+(k/(1/2+D))^2)>7/500 ∧
    (1/2-1/L)*δ/(1/2+δ)>7/500 ∧
    let J := 1/4-(M-2)/16+(1/2-1/L-k)*(1-M/8-(1/2-1/L))
    J*(1/2-δ)^2/((1/2+δ)^2+J)>7/500 := by
  norm_num [M,L,gap,k,D,δ]

theorem width_lower {x y : ℝ} (hx : 0<x) (hy : 0<y) (hxy : 8≤x*y)
    (hs : x+y≤M) : L<x := by
  have a : x*(M-x)≥8 := by
    have z := mul_le_mul_of_nonneg_left (show y≤M-x by linarith) hx.le
    linarith
  by_contra! h
  have z : 0≤(L-x)*(M-L-x) := by
    apply mul_nonneg (sub_nonneg.mpr h)
    unfold M L at *
    linarith
  norm_num [M,L] at a z
  nlinarith only [a,z]

theorem box_budget {x y e A : ℝ} (hx : 0<x) (hy : 0<y) (hxy : 8≤x*y)
    (he : 0≤e) (HS : x+y+e≤M)
    (hA : 0≤A) (hA' : A≤2*e/L) :
    (x*y-8)/(x*y)+A+A^2/4 < 7/500 := by
  have hL : 0<L := by norm_num [L]
  have hM : 0<M := by norm_num [M]
  let d := x+y-Real.sqrt 32
  have hsqrt : (Real.sqrt (32:ℝ))^2 = 32 := Real.sq_sqrt (by norm_num)
  have hlo : Real.sqrt (32:ℝ)≤x+y := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by linarith)
    nlinarith only [hsqrt,hxy,sq_nonneg (x-y)]
  have hd : 0≤d := sub_nonneg.mpr hlo
  have hs : Real.sqrt (32:ℝ)≤M := by linarith
  have hexd : e+d<gap := by
    have hg : M-gap < Real.sqrt (32:ℝ) := by
      by_contra! h
      have hh := pow_le_pow_left₀ (Real.sqrt_nonneg (32:ℝ)) h 2
      rw [hsqrt] at hh
      norm_num [M,gap] at hh
    dsimp [d]
    linarith
  have p8 : 0 < x*y := mul_pos hx hy
  have key : (x*y-8)/(x*y)≤(M/16)*d := by
    calc
      _ ≤ (x*y-8)/8 := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) (by norm_num) hxy
      _ ≤ ((x+y)^2-32)/32 := by nlinarith only [sq_nonneg (x-y)]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (show x+y+Real.sqrt 32≤2*M by linarith) hd
        dsimp [d] at *
        nlinarith only [hsqrt,h]
  rw [show 2*e/L=2*(e/L) by ring] at hA'
  have a : A/2 ≤ e/L := by linarith
  have a2 : A^2/4 ≤ (e/L)^2 := by
    have p := mul_self_le_mul_self (show 0≤A/2 by linarith) a
    nlinarith only [p]
  have eg : e/L≤gap/L := div_le_div_of_nonneg_right (by linarith) hL.le
  have eg2 : (e/L)^2 ≤ (gap/L)^2 := pow_le_pow_left₀ (div_nonneg he hL.le) eg 2
  have dh : (M/16)*d≤(2/L)*d := mul_le_mul_of_nonneg_right (by norm_num [M,L]) hd
  have m : (2/L)*(e+d)<(2/L)*gap := mul_lt_mul_of_pos_left hexd (by positivity)
  have fin : (2/L)*gap+(gap/L)^2<7/500 := by norm_num [M,L,gap]
  calc
    _ ≤ (2/L)*(e+d)+(gap/L)^2 := by
      have ae : A≤(2/L)*e := by convert hA' using 1 <;> ring
      linarith [key,dh,ae,a2,eg2]
    _ < _ := by linarith

theorem normalized_contradiction {x y e A Q g : ℝ}
    (hx : 0<x) (hy : 0<y) (hxy : 8≤x*y) (he : 0≤e) (hS : x+y+e≤M)
    (hA : 0≤A) (hA' : A≤2*e/L)
    (hmin : 8/(x*y)≤Q) (hsave : 7/500≤g)
    (harea : Q≤1-g+A+A^2/4) : False := by
  have b := box_budget hx hy hxy he hS hA hA'
  have e : (x*y-8)/(x*y)=1-8/(x*y) := by
    rw [sub_div,div_self (ne_of_gt (mul_pos hx hy))]
  rw [e] at b
  linarith

#print axioms normalized_contradiction
end OSP.Kuperberg
