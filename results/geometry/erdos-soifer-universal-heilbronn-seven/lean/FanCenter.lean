import Mathlib.Tactic.FieldSimp
import FanData
noncomputable section
namespace Soifer.Fan
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192


/- In cyclic order u₀,v₂,u₁,v₀,u₂,v₁ about the interior point, the
three minors of the u's give positive weights a,b,c. Each intervening
area is larger than the sum of two weight ratios. -/
private theorem ratios (a b : F) (ha : 0 < a) (hb : 0 < b) :
    2 ≤ a/b + b/a := by
  field_simp
  nlinarith [sq_nonneg (a-b)]

private theorem center (a b c x y z p q r d e f : F)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hd : b*d = a*x + c*r) (he : c*e = b*y + a*p)
    (hf : a*f = c*z + b*q) (hs : x+y+z+d+e+f ≤ 9) : False := by
  have h₁ : a/b+c/b < d := by
    rw [← add_div, div_lt_iff₀ hb,mul_comm,hd]
    nlinarith [mul_lt_mul_of_pos_left hx ha, mul_lt_mul_of_pos_left hr hc]
  have h₂ : b/c+a/c < e := by
    rw [← add_div, div_lt_iff₀ hc,mul_comm,he]
    nlinarith [mul_lt_mul_of_pos_left hy hb, mul_lt_mul_of_pos_left hp ha]
  have h₃ : c/a+b/a < f := by
    rw [← add_div, div_lt_iff₀ ha,mul_comm,hf]
    nlinarith [mul_lt_mul_of_pos_left hz hc, mul_lt_mul_of_pos_left hq hb]
  linarith only [h₁,h₂,h₃, ratios _ _ ha hb, ratios _ _ ha hc, ratios _ _ hb hc, hx,hy,hz,hs]

/- The two surviving sign patterns for this argument differ by reflection. -/
theorem leaf6 {x : Data F} (h : Feasible x)
    (_t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (t234 : 0 < x.d23 - x.d24 + x.d34 - 1)
    (_t345 : 0 < -x.d34 + x.d35 - x.d45 - 1)
    (t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (_t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (_t134 : 0 < x.d13 - x.d14 + x.d34 - 1)
    (_t235 : 0 < x.d23 - x.d25 + x.d35 - 1)
    (t245 : 0 < -x.d24 + x.d25 - x.d45 - 1)
    (_t346 : 0 < -x.d34 + x.d36 - x.d46 - 1)
    (_t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (_t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (_t135 : 0 < x.d13 - x.d15 + x.d35 - 1)
    (t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (_t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (t246 : 0 < -x.d24 + x.d26 - x.d46 - 1)
    (_t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (_t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (_t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (_t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (_t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    : False := by
  apply center (-x.d24 + x.d25 - x.d45)
    (x.d45)
    (x.d24)
    (x.d14)
    (x.d23 - x.d24 + x.d34)
    (x.d45 - x.d46 + x.d56)
    (x.d34)
    (-x.d24 + x.d26 - x.d46)
    (x.d14 - x.d15 + x.d45)
    (x.d12 - x.d14 + x.d24)
    (-x.d34 + x.d35 - x.d45)
    (x.d46)
  · linarith only [t245]
  · linarith only [h.p45]
  · linarith only [h.p24]
  · linarith only [h.p14]
  · linarith only [t234]
  · linarith only [t456]
  · linarith only [h.p34]
  · linarith only [t246]
  · linarith only [t145]
  · linear_combination (-1) * h.r1245
  · linear_combination (1) * h.r2345
  · linear_combination (1) * h.r2456
  · linarith only [h.a12356]

theorem leaf11 {x : Data F} (h : Feasible x)
    (t123 : 0 < x.d12 - x.d13 + x.d23 - 1)
    (_t234 : 0 < -x.d23 + x.d24 - x.d34 - 1)
    (t345 : 0 < x.d34 - x.d35 + x.d45 - 1)
    (_t456 : 0 < x.d45 - x.d46 + x.d56 - 1)
    (_t124 : 0 < x.d12 - x.d14 + x.d24 - 1)
    (_t134 : 0 < -x.d13 + x.d14 - x.d34 - 1)
    (t235 : 0 < -x.d23 + x.d25 - x.d35 - 1)
    (_t245 : 0 < x.d24 - x.d25 + x.d45 - 1)
    (_t346 : 0 < x.d34 - x.d36 + x.d46 - 1)
    (_t356 : 0 < x.d35 - x.d36 + x.d56 - 1)
    (_t125 : 0 < x.d12 - x.d15 + x.d25 - 1)
    (t135 : 0 < -x.d13 + x.d15 - x.d35 - 1)
    (_t145 : 0 < x.d14 - x.d15 + x.d45 - 1)
    (t236 : 0 < x.d23 - x.d26 + x.d36 - 1)
    (_t246 : 0 < x.d24 - x.d26 + x.d46 - 1)
    (_t256 : 0 < x.d25 - x.d26 + x.d56 - 1)
    (_t126 : 0 < x.d12 - x.d16 + x.d26 - 1)
    (_t136 : 0 < x.d13 - x.d16 + x.d36 - 1)
    (_t146 : 0 < x.d14 - x.d16 + x.d46 - 1)
    (_t156 : 0 < x.d15 - x.d16 + x.d56 - 1)
    : False := by
  apply center (-x.d23 + x.d25 - x.d35)
    (x.d23)
    (x.d35)
    (x.d36)
    (x.d34 - x.d35 + x.d45)
    (x.d12 - x.d13 + x.d23)
    (x.d34)
    (-x.d13 + x.d15 - x.d35)
    (x.d23 - x.d26 + x.d36)
    (x.d35 - x.d36 + x.d56)
    (-x.d23 + x.d24 - x.d34)
    (x.d13)
  · linarith only [t235]
  · linarith only [h.p23]
  · linarith only [h.p35]
  · linarith only [h.p36]
  · linarith only [t345]
  · linarith only [t123]
  · linarith only [h.p34]
  · linarith only [t135]
  · linarith only [t236]
  · linear_combination (-1) * h.r2356
  · linear_combination (1) * h.r2345
  · linear_combination (1) * h.r1235
  · linarith only [h.a12456]

end Soifer.Fan
