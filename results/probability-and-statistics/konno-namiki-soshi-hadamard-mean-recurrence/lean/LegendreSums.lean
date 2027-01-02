import General
import Conv
import PowerUnique

noncomputable section
open Filter Finset Matrix MeasureTheory Set Real Function
open scoped Classical ComplexConjugate BigOperators Matrix Interval
namespace KNS

theorem legendre_exact (L : ScalarWalk.LegendreGF) (C : Coin) :
    let r := ‖C.C 0 0‖
    let s := Real.sqrt (1-r^2)
    ∀ n : ℕ,
      A C n=(n:ℝ)-2*s^2*∑ j∈range n,((n-j:ℕ):ℝ)*ScalarWalk.leg (2*r^2-1) j ∧
      B C n=(n:ℝ)-2*s^2*∑ j∈range (n-1),((n-1-j:ℕ):ℝ)*ScalarWalk.leg (2*r^2-1) j := by
  dsimp only
  let r := ‖C.C 0 0‖
  let s := Real.sqrt (1-r^2)
  have hr0 : 0≤r := norm_nonneg _
  have hr1 : r≤1 := by have H := (gauge_norms C).1; dsimp [r]; nlinarith [sq_nonneg ‖C.C 0 1‖]
  have hx : |2*r^2-1|≤1 := abs_le.2 ⟨by nlinarith [sq_nonneg r],by nlinarith⟩
  let a := fun n : ℕ=>(n:ℝ)-2*s^2*ScalarWalk.wt (ScalarWalk.leg (2*r^2-1)) n
  let b := fun n : ℕ=>(n:ℝ)-2*s^2*ScalarWalk.wt (ScalarWalk.leg (2*r^2-1)) (n-1)
  have hea : A C=a := ScalarWalk.power_unique _ _ (by norm_num : (0:ℝ)<1) (fun z hz hz1=>by
    have H := (all_coins_GF C z hz.le hz1).1
    have H' := ScalarWalk.coeffA (ScalarWalk.leg (2*r^2-1)) s (show ‖z‖<1 by rwa [Real.norm_eq_abs,abs_of_nonneg hz.le])
      (L (2*r^2-1) z hx (by rwa [abs_of_nonneg hz.le]))
    simp only [div_eq_mul_inv,one_mul] at H H'
    exact ⟨_,H,H'⟩)
  have heb : B C=b := ScalarWalk.power_unique _ _ (by norm_num : (0:ℝ)<1) (fun z hz hz1=>by
    have H := (all_coins_GF C z hz.le hz1).2
    have H' := ScalarWalk.coeffB (ScalarWalk.leg (2*r^2-1)) s (show ‖z‖<1 by rwa [Real.norm_eq_abs,abs_of_nonneg hz.le])
      (L (2*r^2-1) z hx (by rwa [abs_of_nonneg hz.le]))
    simp only [div_eq_mul_inv,one_mul] at H H'
    exact ⟨_,H,H'⟩)
  intro n
  exact ⟨congrFun hea n,congrFun heb n⟩
end KNS
