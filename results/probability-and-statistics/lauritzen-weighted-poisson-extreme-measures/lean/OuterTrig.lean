import Moments
open Real Finset
namespace OuterTrig
theorem block (h m k : ℕ) (u c : ℝ) (hk : h+k ≤ m)
    (hu : c ≤ 1 - cos ((k:ℝ)*u)) :
    ((m-(h+k):ℕ):ℝ)*c ≤ 4 * ∑ i ∈ Ico h m, (1-cos (((i+1:ℕ):ℝ)*u)) := by
  let f := fun i : ℕ => 1-cos (((i+1:ℕ):ℝ)*u)
  have nn : ∀ i, 0 ≤ f i := fun i => sub_nonneg.mpr (cos_le_one _)
  have bound (g : ℕ → ℕ) (inj : Function.Injective g)
      (hg : ∀ i ∈ Ico (h+k) m, g i ∈ Ico h m) :
      ∑ i ∈ Ico (h+k) m, f (g i) ≤ ∑ j ∈ Ico h m, f j := by
    rw [← sum_image inj.injOn]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hg) (fun i _ _ => nn i)
  have b1 := bound id Function.injective_id (by simp only [mem_Ico,id]; intros; omega)
  let g := fun i : ℕ => i-k
  have b2 : ∑ i ∈ Ico (h+k) m, f (g i) ≤ ∑ j ∈ Ico h m, f j := by
    have inj : Set.InjOn g ↑(Ico (h+k) m) := by
      simp only [Set.InjOn,mem_coe,mem_Ico,g]; intros; omega
    rw [← sum_image inj]
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => nn i)
    simp only [image_subset_iff,mem_Ico,g]; intros; omega
  have hp : ∑ _i ∈ Ico (h+k) m, c ≤ ∑ i ∈ Ico (h+k) m, 2*(f i+f (g i)) := by
    apply sum_le_sum
    intro i hi
    have hik : k ≤ i := by have := (mem_Ico.mp hi).1; omega
    let x := ((i+1:ℕ):ℝ)*u
    let y := ((g i+1:ℕ):ℝ)*u
    have d : (k:ℝ)*u = x-y := by unfold x y g; rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub hik]; ring
    apply hu.trans
    rw [d, cos_sub]
    change _ ≤ 2*((1-cos x)+(1-cos y))
    nlinarith [sin_sq_add_cos_sq x, sin_sq_add_cos_sq y,
      sq_nonneg (sin x + sin y), sq_nonneg (cos x + cos y - 2)]
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico, ← mul_sum, sum_add_distrib] at hp
  change _ ≤ 4 * ∑ j ∈ Ico h m, f j
  simp only [id] at b1
  linarith
end OuterTrig
