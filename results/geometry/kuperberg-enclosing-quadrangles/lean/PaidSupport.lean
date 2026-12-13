import FlankArea

namespace OSP.Kuperberg
open MeasureTheory Set

theorem divisor_half_interval {f d : ℝ} (hd : 0<d) (hf : |f|≤d) :
    0≤(1/2:ℝ)-f/(2*d) ∧ (1/2:ℝ)-f/(2*d)≤1 ∧
    0≤(1/2:ℝ)+f/(2*d) ∧ (1/2:ℝ)+f/(2*d)≤1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hf
  have hd' : 0<2*d := by linarith
  have hu' : f/(2*d)≤1/2 := (div_le_iff₀ hd').2 (by linarith)
  have hl' : -(1/2:ℝ)≤f/(2*d) := (le_div_iff₀ hd').2 (by linarith)
  constructor <;> (try constructor) <;> (try constructor) <;> linarith

theorem paid_inside_support {S : Set XY} {r t x y m : ℝ}
    (hv : Convex ℝ S) (hf : volume S ≠ ⊤)
    (hA : ((1,-1):XY)∈S) (hB : ((1,1):XY)∈S) (hT : ((r,t):XY)∈S)
    (hz : ((x,y):XY)∈S) (hr : 1<r) (hx : x≤r)
    (hbase : r-1≤(volume S).toReal)
    (hm₁ : |m*(1-t)|≤r-1) (hm₂ : |m*(1+t)|≤r-1) :
    x+m*y ≤ r+m*t+2*((volume S).toReal-(r-1)) := by
  have h₁ := divisor_half_interval (sub_pos.mpr hr) hm₁
  have h₂ := divisor_half_interval (sub_pos.mpr hr) hm₂
  have f := both_flanks_charged hv hf hA hB hT hz hr hx hbase
  change max 0 ((1+t)*(x-r)-(r-1)*(y-t)) +
    max 0 ((1-t)*(x-r)+(r-1)*(y-t)) ≤ _ at f
  have e := flank_support_algebra hr h₁.1 h₂.2.2.1 h₁.2.1 h₂.2.2.2 f
  linarith

theorem shadow_beyond_box {u v s a h : ℝ}
    (hu : u≤1-h) (hv0 : 0≤v) (hv1 : v≤1) (ha0 : 0≤a) (ha1 : a≤1)
    (hs : |s| *max a (1-a)≤h) : u+s*v≤1+s*a := by
  have hh : |v-a|≤max a (1-a) :=
    abs_le.mpr ⟨by linarith [le_max_left a (1-a)],by linarith [le_max_right a (1-a)]⟩
  have k := mul_le_mul_of_nonneg_left hh (abs_nonneg s)
  rw [←abs_mul] at k
  linarith [le_abs_self (s*(v-a))]

#print axioms paid_inside_support
#print axioms shadow_beyond_box
end OSP.Kuperberg
