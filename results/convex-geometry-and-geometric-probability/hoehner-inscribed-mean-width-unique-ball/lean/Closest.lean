import Base
namespace Hoehner
open scoped RealInnerProductSpace InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {N : ℕ}
lemma closest_pair (a : Fin N → E) (hn : 3 ≤ N)
    (ha : ∀ i, ‖a i‖ = 1) (hin : Function.Injective a) :
    ∃ i j, i ≠ j ∧ -1 < ⟪a i,a j⟫_ℝ ∧ ⟪a i,a j⟫_ℝ < 1 ∧
      ∀ k l, k ≠ l → ⟪a k,a l⟫_ℝ ≤ ⟪a i,a j⟫_ℝ := by
  classical
  let u : Fin N := ⟨0,by omega⟩
  let v : Fin N := ⟨1,by omega⟩
  let w : Fin N := ⟨2,by omega⟩
  have huv : u ≠ v := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  have huw : u ≠ w := by intro h; have h0 : (0:ℕ) = 2 := congrArg Fin.val h; omega
  have hvw : v ≠ w := by intro h; have h0 : (1:ℕ) = 2 := congrArg Fin.val h; omega
  let s := Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2)
  have hm (i j : Fin N) (h : i ≠ j) : (i,j) ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  obtain ⟨⟨i,j⟩,hij,hmax⟩ := s.exists_max_image
    (fun p => ⟪a p.1,a p.2⟫_ℝ) ⟨_,hm u v huv⟩
  have he : i ≠ j := (Finset.mem_filter.mp hij).2
  have H (k l) (h : k ≠ l) : ⟪a k,a l⟫_ℝ ≤ ⟪a i,a j⟫_ℝ := hmax _ (hm k l h)
  refine ⟨i,j,he,?_,?_,H⟩
  · by_contra! hb
    have aux (k : Fin N) (hk : u ≠ k) : a k = -a u := by
      have hs := norm_add_sq_real (a u) (a k)
      rw [ha,ha] at hs
      have hz : ‖a u + a k‖ = 0 := by nlinarith [H u k hk]
      have ho := norm_eq_zero.mp hz
      rw [← zero_add (a k), ← neg_add_cancel (a u),add_assoc,ho,add_zero]
    exact hvw (hin ((aux v huv).trans (aux w huw).symm))
  · have hs := norm_sub_sq_real (a i) (a j)
    rw [ha,ha] at hs
    have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hin.ne he)))
    linarith
end Hoehner
