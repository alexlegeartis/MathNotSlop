import BarrierCollisionTail
open scoped BigOperators
namespace OSP.Erdos413

theorem finite_inverse_square_tail (P : Finset ℕ) {A : ℕ} (hA : 0<A)
    (hP : ∀ p ∈ P, A < p) :
    (∑ p ∈ P, (1:ℝ)/(p:ℝ)^2) ≤ 1/(A:ℝ) := by
  let M := P.sup id + 1
  let f (n : ℕ) := (1:ℝ)/((n+1:ℕ):ℝ)^2
  have Hsub : P.image (fun p => p-1) ⊆ Finset.Ico A (A+M) := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    have h1 := hP p hp
    have h2 : p ≤ P.sup id := Finset.le_sup (f:=id) hp
    exact Finset.mem_Ico.mpr ⟨by omega,by dsimp [M];omega⟩
  have Heq : (∑ p ∈ P.image (fun p => p-1), f p) = ∑ p ∈ P, (1:ℝ)/(p:ℝ)^2 := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro p hp
      dsimp [f]
      have h := hP p hp
      rw [show p-1+1=p by omega]
    · intro a ha b hb hab
      have ha' := hP a ha
      have hb' := hP b hb
      change a-1=b-1 at hab
      omega
  rw [← Heq]
  calc
    _ ≤ ∑ p ∈ Finset.Ico A (A+M), f p :=
      Finset.sum_le_sum_of_subset_of_nonneg Hsub (by intro i _ _; dsimp [f]; positivity)
    _ = ∑ i ∈ Finset.range M, (1:ℝ)/(A+i+1:ℕ)^2 := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    _ ≤ 1/(A:ℝ) := (inverse_square_telescope A M hA).trans (sub_le_self _ (by positivity))

theorem shifted_prime_defect (P : Finset ℕ) {A m : ℕ} (hA : 0<A) (hm : 2*m≤A)
    (hP : ∀ p ∈ P, A < p) :
    (∑ p ∈ P, (1:ℝ)/((p:ℝ)-m)^2) ≤ 4/(A:ℝ) := by
  have R : ∀ p ∈ P, (1:ℝ)/((p:ℝ)-m)^2 ≤ 4/(p:ℝ)^2 := by
    intro p hp
    have h := hP p hp
    have hh : (2:ℝ)*(m:ℝ) < (p:ℝ) := by exact_mod_cast (show 2*m<p by omega)
    have hpos : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
    have hsub : (0:ℝ)<(p:ℝ)-m := by linarith
    have hk : (p:ℝ)/2 ≤ (p:ℝ)-m := by linarith
    have hsq := pow_le_pow_left₀ (show (0:ℝ)≤(p:ℝ)/2 by positivity) hk 2
    have D := div_le_div_of_nonneg_left (show (0:ℝ)≤1 by norm_num) (by positivity : 0<((p:ℝ)/2)^2) hsq
    refine D.trans_eq ?_
    field_simp
    <;> ring
  calc
    _ ≤ ∑ p ∈ P, (4:ℝ)/(p:ℝ)^2 := Finset.sum_le_sum R
    _ = 4 * (∑ p ∈ P, (1:ℝ)/(p:ℝ)^2) := by rw [Finset.mul_sum]; simp only [mul_one_div]
    _ ≤ 4/(A:ℝ) := by simpa only [mul_one_div] using
      (mul_le_mul_of_nonneg_left (finite_inverse_square_tail P hA hP) (show (0:ℝ)≤4 by norm_num))

#print axioms shifted_prime_defect
end OSP.Erdos413
