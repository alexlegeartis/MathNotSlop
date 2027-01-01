import Base
namespace BMR
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]
    [IsScalarTower ℝ ℂ X]

lemma realSpectrum_of_quadratic (A : Operator X) (c : ℂ) (hc : c.im = 0)
    (h : A * A = algebraMap ℂ (Operator X) c * A) : RealSpectrum A := by
  intro z hz
  by_contra hn
  have hnz : z ≠ 0 := by rintro rfl; exact hn rfl
  have hnc : z ≠ c := by rintro rfl; exact hn hc
  let g := algebraMap ℂ (Operator X)
  have he : (g z - A) * (g (z-c) + A) = g (z*(z-c)) := by
    have hu : A * g (z-c) = g (z-c) * A := (Algebra.commutes (z-c) A).symm
    rw [sub_mul, mul_add, mul_add, hu, h, map_mul, map_sub, sub_mul]
    change g z * (g z - g c) + g z * A - (g z * A - g c * A + g c * A) = _
    rw [sub_add_cancel, add_sub_cancel_right]
  have C (u : ℂ) (B : Operator X) : Commute (g u) B := Algebra.commutes u B
  have comm : Commute (g z - A) (g (z-c) + A) :=
    ((C z (g (z-c))).sub_left (C (z-c) A).symm).add_right
      ((C z A).sub_left (Commute.refl A))
  apply spectrum.mem_iff.mp hz
  refine (comm.isUnit_mul_iff.mp ?_).1
  rw [he]
  exact (isUnit_iff_ne_zero.mpr (mul_ne_zero hnz (sub_ne_zero.mpr hnc))).map g

lemma spectrum_rank_family {R : Submodule ℝ X} {A : Operator X} (ha : A ∈ rankFamily R) :
    RealSpectrum A := by
  obtain ⟨r,hr,f,hf,rfl⟩ := ha
  apply realSpectrum_of_quadratic _ (f r) (hf r hr)
  apply ContinuousLinearMap.ext
  intro x
  change f (f x • r) • r = f r • (f x • r)
  rw [map_smul, smul_eq_mul, smul_smul, mul_comm]
end BMR
