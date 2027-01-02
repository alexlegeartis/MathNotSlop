import LegendreSums
import ConvComplex
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

noncomputable section
open Filter Finset Matrix Set Real Function
open scoped Classical ComplexConjugate BigOperators Matrix
namespace KNS

def complexQ (x : ℝ) (z : ℂ) : ℂ := 1-2*(x:ℂ)*z+z^2

-- The DLMF analytic Legendre generating function in the open unit disk;
-- principal complex power is the normalized branch because Q avoids the cut.
def LegendreGFComplex : Prop := ∀ (x : ℝ) (z : ℂ),|x|≤1 → ‖z‖<1 →
  HasSum (fun n=>((ScalarWalk.leg x n:ℝ):ℂ)*z^n) ((complexQ x z)^(-(1/2:ℂ)))

theorem complexQ_avoid_cut (x : ℝ) (z : ℂ) (hx : |x|≤1) (hz : ‖z‖<1) :
    (complexQ x z).im≠0 ∨ 0<(complexQ x z).re := by
  have hn := norm_nonneg z
  have hnorm : z.re^2+z.im^2<1 := by
    have H := Complex.normSq_eq_norm_sq z
    simp [Complex.normSq,←pow_two] at H
    nlinarith
  have hr := abs_le.mp hx
  by_cases hi : (complexQ x z).im=0
  · right
    have he : z.im*(z.re-x)=0 := by
      unfold complexQ at hi
      simp [Complex.mul_im,pow_two] at hi
      nlinarith
    unfold complexQ
    simp [Complex.mul_re,pow_two]
    rcases mul_eq_zero.mp he with hz0|hxr
    · have hnorm0 := hnorm
      rw [hz0] at hnorm0
      have hz1 : z.re^2<1 := by simpa using hnorm0
      rw [hz0]
      simp only [zero_mul,sub_zero]
      have hB : x*z.re≤|z.re| := by
        calc x*z.re≤|x*z.re| := le_abs_self _
             _=|x| * |z.re| := abs_mul _ _
             _≤|z.re| := mul_le_of_le_one_left (abs_nonneg _) hx
      have ha : |z.re|<1 := (sq_lt_one_iff_abs_lt_one _).1 hz1
      nlinarith [sq_abs z.re,sq_pos_of_pos (sub_pos.mpr ha)]
    · have hxr' : z.re=x := sub_eq_zero.mp hxr
      rw [←hxr']
      nlinarith
  · exact Or.inl hi

theorem complex_GF (LR : ScalarWalk.LegendreGF) (LC : LegendreGFComplex) (C : Coin) (z : ℂ) (hz : ‖z‖<1) :
    let r := ‖C.C 0 0‖
    let s := Real.sqrt (1-r^2)
    let p := (complexQ (2*r^2-1) z)^(-(1/2:ℂ))
    HasSum (fun n=>((A C n:ℝ):ℂ)*z^n) (z/(1-z)^2*(1-2*(s:ℂ)^2*p)) ∧
    HasSum (fun n=>((B C n:ℝ):ℂ)*z^n) (z/(1-z)^2*(1-2*(s:ℂ)^2*z*p)) := by
  dsimp only
  let r := ‖C.C 0 0‖
  let s := Real.sqrt (1-r^2)
  have hr0 : 0≤r := norm_nonneg _
  have hr1 : r≤1 := by have H := (gauge_norms C).1; dsimp [r]; nlinarith [sq_nonneg ‖C.C 0 1‖]
  have hx : |2*r^2-1|≤1 := abs_le.2 ⟨by nlinarith [sq_nonneg r],by nlinarith⟩
  have hp := LC (2*r^2-1) z hx hz
  have ha := ComplexWalk.coeffA (fun j=>((ScalarWalk.leg (2*r^2-1) j:ℝ):ℂ)) (s:ℂ) hz hp
  have hb := ComplexWalk.coeffB (fun j=>((ScalarWalk.leg (2*r^2-1) j:ℝ):ℂ)) (s:ℂ) hz hp
  refine ⟨ha.congr_fun (fun n=>?_ ),hb.congr_fun (fun n=>?_ )⟩
  · rw [(legendre_exact LR C n).1,ComplexWalk.cast_wt] <;> push_cast <;> rfl
  · rw [(legendre_exact LR C n).2,ComplexWalk.cast_wt] <;> push_cast <;> rfl
end KNS
