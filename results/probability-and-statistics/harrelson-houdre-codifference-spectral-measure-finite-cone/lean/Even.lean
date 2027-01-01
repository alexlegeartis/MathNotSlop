import Core
open scoped ComplexConjugate
namespace Codiff
lemma circ_at_one {m : ℕ} (u : Vec m) (h : Circ u) (hz : sqpoly u 1 = 0) : u = 0 := by
  have he : poly u 1 = 0 := Complex.normSq_eq_zero.mp hz
  have hr := congrArg Complex.re he
  simp [poly, Complex.re_sum] at hr
  apply (mass_eq_zero u).mp
  unfold mass
  calc
    _ = ∑ i, (-2:ℝ) * (u i).re := Finset.sum_congr rfl fun i _ => by linarith [h i]
    _ = 0 := by rw [← Finset.mul_sum, hr, mul_zero]

lemma real_even {m : ℕ} (u : Vec m) (h : RealVec u) (z : ℂ) :
    sqpoly u (conj z) = sqpoly u z := by
  have e : poly u (conj z) = conj (poly u z) := by
    unfold poly
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : conj (u i) = u i := by apply Complex.ext <;> simp [h i]
    rw [map_mul,map_pow,hi]
  unfold sqpoly
  rw [e,Complex.normSq_conj]
end Codiff
