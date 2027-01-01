import Gap
import GapBound
namespace DK
open Finset
noncomputable def M2 (p : Params) (t j : ℕ) :=
 ∑ n∈range (j+t+1), (n:ℝ)^2*GP p t j n
lemma M2_on (p : Params) (t j L : ℕ) (hL : j+t<L) :
 M2 p t j=∑ n∈range L,(n:ℝ)^2*GP p t j n := by
 unfold M2; apply sum_subset (range_mono (by omega))
 intro n hn hnot
 have hh : j+t<n := by rw [mem_range] at hnot; omega
 rw [GP_support p t j n hh,mul_zero]
lemma M2_init (p : Params) (j : ℕ) : M2 p 0 j=(j:ℝ)^2 := by
 unfold M2
 simp only [Nat.add_zero,GP_zero,mul_ite,mul_one,mul_zero]
 rw [sum_ite_eq]
 simp
lemma M2_step0 (p : Params) (t : ℕ) :
 M2 p (t+1) 0=(1-p.d)*M2 p t 0+p.d*M2 p t 1 := by
 rw [M2_on p (t+1) 0 (t+2) (by omega),M2_on p t 0 (t+2) (by omega),M2_on p t 1 (t+2) (by omega)]
 simp_rw [GP_step0,mul_sum]
 rw [← sum_add_distrib]
 apply sum_congr rfl; intro i hi; ring
lemma M2_steppos (p : Params) (t j : ℕ) (hj : 0<j) :
 M2 p (t+1) j=u p*M2 p t (j+1)+v p*M2 p t (j-1)+w p*M2 p t j := by
 let L := j+t+2
 rw [M2_on p (t+1) j L (by dsimp [L]; omega),M2_on p t (j+1) L (by dsimp [L]; omega),
   M2_on p t (j-1) L (by dsimp [L]; omega),M2_on p t j L (by dsimp [L]; omega)]
 simp_rw [GP_steppos p t j _ hj,mul_sum]
 rw [← sum_add_distrib,← sum_add_distrib]
 apply sum_congr rfl; intro i hi; ring
lemma M2_bound (p : Params) (t j : ℕ) : M2 p t j ≤ ((j:ℝ)+p.d*t)^2+t := by
 exact gap_second p (M2 p) (M2_init p) (M2_step0 p) (M2_steppos p) t j
end DK
