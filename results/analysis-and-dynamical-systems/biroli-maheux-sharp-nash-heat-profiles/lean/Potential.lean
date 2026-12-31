import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
open Real Filter Set
open scoped Topology
noncomputable section
namespace BM

def Y (x : ℝ) : ℝ := Real.log (1+x^2)
def U (x : ℝ) : ℝ := (1+x^2)*Y x
def U1 (x : ℝ) : ℝ := 2*x*(Y x+1)
def U2 (x : ℝ) : ℝ := 2*(Y x+1)+4*(1-Real.exp (-Y x))
def potential (t x : ℝ) : ℝ := U x-t*((U1 x)^2/4-U2 x/2)
def G (t y : ℝ) : ℝ := Real.exp y*(y-t*(y+1)^2)
def R (t y : ℝ) : ℝ := t*((y+1)^2+(y+1)+2-2*Real.exp (-y))
def P (t y : ℝ) : ℝ := G t y + R t y
def z0 (t : ℝ) : ℝ := 1/t-3
def scale (t : ℝ) : ℝ := Real.exp (z0 t)

theorem Y_nonneg (x : ℝ) : 0 ≤ Y x := Real.log_nonneg (by linarith [sq_nonneg x])
theorem exp_Y (x : ℝ) : Real.exp (Y x)=1+x^2 := Real.exp_log (by positivity)

theorem U_deriv (x : ℝ) : HasDerivAt U (U1 x) x := by
  have h : HasDerivAt (fun z : ℝ => 1+z^2) (2*x) x := by
    have hh := (hasDerivAt_pow (𝕜 := ℝ) 2 x).const_add 1
    change HasDerivAt (fun z : ℝ => 1+z^2) (2*x^1) x at hh
    simpa only [pow_one] using hh
  have hl := h.log (by positivity : 1 + x^2 ≠ 0)
  have hh := h.mul hl
  change HasDerivAt U (2*x*Y x+(1+x^2)*(2*x/(1+x^2))) x at hh
  convert hh using 2
  unfold U1
  field_simp <;> ring

theorem U1_deriv (x : ℝ) : HasDerivAt U1 (U2 x) x := by
  have h : HasDerivAt (fun z : ℝ => 1+z^2) (2*x) x := by
    have hh := (hasDerivAt_pow (𝕜 := ℝ) 2 x).const_add 1
    change HasDerivAt (fun z : ℝ => 1+z^2) (2*x^1) x at hh
    simpa only [pow_one] using hh
  have hl := h.log (by positivity : 1 + x^2 ≠ 0)
  have he : Real.exp (-Y x)=(1+x^2)⁻¹ := by rw [Real.exp_neg, exp_Y]
  have hh := ((hasDerivAt_id x).const_mul 2).mul (hl.add_const 1)
  simp only [id_eq, mul_one] at hh
  change HasDerivAt U1 (2*(Y x+1)+(2*x)*(2*x/(1+x^2))) x at hh
  convert hh using 2
  unfold U2
  rw [he]
  field_simp <;> ring

theorem potential_eq (t x : ℝ) : potential t x=P t (Y x) := by
  unfold potential P G R U U1 U2
  rw [exp_Y]
  ring

theorem exp_mul_one_sub_le (z : ℝ) : Real.exp z*(1-z)≤1 := by
  have h := Real.add_one_le_exp (-z)
  have h' := mul_le_mul_of_nonneg_left h (Real.exp_nonneg z)
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h'
  nlinarith only [h']

theorem G_center (t : ℝ) (ht : t≠0) : G t (z0 t)=(1-4*t)*scale t := by
  unfold G scale z0
  field_simp
  <;> ring

theorem G_max (t : ℝ) (ht : 0<t) (ht' : t≤1/4) (y : ℝ) :
    G t y≤(1-4*t)*scale t := by
  let z := y-z0 t
  have hz : y=z0 t+z := by dsimp [z]; ring
  have hpoly : y-t*(y+1)^2=(1-4*t)*(1-z)-t*z^2 := by
    rw [hz]
    unfold z0
    field_simp
    <;> ring
  have hex : Real.exp y=scale t*Real.exp z := by rw [hz, Real.exp_add]; rfl
  rw [G,hpoly,hex]
  have h := mul_le_mul_of_nonneg_left (exp_mul_one_sub_le z) (show 0≤1-4*t by linarith)
  have h₂ : 0≤Real.exp z*(t*z^2) := mul_nonneg (Real.exp_nonneg _) (by positivity)
  have h₃ : Real.exp z*((1-4*t)*(1-z)-t*z^2) ≤ 1-4*t := by nlinarith only [h,h₂]
  calc
    scale t*Real.exp z*((1-4*t)*(1-z)-t*z^2)
      = scale t*(Real.exp z*((1-4*t)*(1-z)-t*z^2)) := by ring
    _ ≤ scale t*(1-4*t) := mul_le_mul_of_nonneg_left h₃ (Real.exp_nonneg _)
    _ = _ := by ring

theorem R_nonneg {t y : ℝ} (ht : 0≤t) (hy : 0≤y) : 0≤R t y := by
  have he : Real.exp (-y)≤1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  unfold R
  apply mul_nonneg ht
  nlinarith

theorem R_upper {t y : ℝ} (ht : 0≤t) (hy : 0≤y) :
    R t y≤t*(y^2+3*y+4) := by
  unfold R
  apply mul_le_mul_of_nonneg_left _ ht
  nlinarith [Real.exp_pos (-y)]

theorem P_upper (t : ℝ) (ht : 0<t) (ht' : t≤1/8) (y : ℝ) (hy : 0≤y) :
    P t y≤(1-4*t)*scale t+12/t := by
  by_cases h : y≤2/t
  · have hs : 0≤2/t := by positivity
    have hsq : y^2≤(2/t)^2 := by gcongr
    have hR := R_upper (le_of_lt ht) hy
    have hq : t*(y^2+3*y+4)≤12/t := by
      apply (le_div_iff₀ ht).2
      have hh : t*y≤2 := by
        have := (le_div_iff₀ ht).1 h
        nlinarith
      have hh0 : 0≤t*y := by positivity
      have hs2 : (t*y)^2≤2^2 := by gcongr
      nlinarith [mul_nonneg (show 0≤1-t by linarith) (show 0≤t*y by positivity),
        sq_nonneg t, mul_nonneg (show 0≤t by positivity) (show 0≤1-t by linarith)]
    unfold P
    linarith [G_max t ht (by linarith) y]
  · have hyt : 2≤t*y := by
      have hh := (div_lt_iff₀ ht).1 (lt_of_not_ge h)
      nlinarith
    have hy16 : 16≤y := by
      by_contra hn
      have hlt : y<16 := lt_of_not_ge hn
      have hh := mul_lt_mul_of_pos_left hlt ht
      nlinarith
    have hG : G t y≤ -(t*y^2/2)*Real.exp y := by
      unfold G
      have hp : y-t*(y+1)^2≤ -(t*y^2/2) := by
        nlinarith [mul_nonneg (show 0≤y by positivity) (show 0≤t*y-2 by linarith),
          mul_nonneg (show 0≤t by positivity) (show 0≤y by positivity)]
      have := mul_le_mul_of_nonneg_left hp (Real.exp_nonneg y)
      nlinarith only [this]
    have he : 8≤Real.exp y := by linarith [Real.add_one_le_exp y]
    have hR : R t y≤2*t*y^2 := by
      have hq : y^2+3*y+4≤2*y^2 := by nlinarith [mul_nonneg (show 0≤y-16 by linarith) hy]
      have h := mul_le_mul_of_nonneg_left hq (le_of_lt ht)
      nlinarith only [R_upper (le_of_lt ht) hy,h]
    have hE : 4*t*y^2 ≤ (t*y^2/2)*Real.exp y := by
      have h := mul_le_mul_of_nonneg_left he (show 0≤t*y^2/2 by positivity)
      nlinarith only [h]
    have hP : P t y≤0 := by unfold P; nlinarith only [hG,hR,hE,show 0≤t*y^2 by positivity]
    have hn : 0≤(1-4*t)*scale t+12/t := by
      unfold scale
      have : 0≤1-4*t := by linarith
      positivity
    exact hP.trans hn
end BM

