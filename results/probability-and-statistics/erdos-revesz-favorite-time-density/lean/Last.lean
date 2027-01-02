import Edges
namespace ER
theorem exit_witness {f : Path} {t : ℕ} {x : ℤ} (h : 0 < occ f t x) (hne : f t ≠ x)
    (hs : ∀ i, f (i+1) = f i+1 ∨ f (i+1) = f i-1) :
    ∃ i < t, f i = x ∧ (∀ j, i < j → j ≤ t → f j ≠ x) ∧
      (x < f t → f (i+1) = x+1) ∧ (f t < x → f (i+1) = x-1) := by
  let S := (Finset.range t).filter fun j => f j = x
  have ne : S.Nonempty := Finset.card_pos.mp h
  let i := S.max' ne
  obtain ⟨ht,hx⟩ := Finset.mem_filter.mp (S.max'_mem ne)
  have hit : i < t := Finset.mem_range.mp ht
  have hi : f i = x := hx
  have L : ∀ j, i < j → j ≤ t → f j ≠ x := by
    intro j hj hle he
    rcases hle.eq_or_lt with rfl|lt
    · exact hne he
    · exact hj.not_ge (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,he⟩))
  refine ⟨i,hit,hi,L,?_⟩
  simpa only [hi] using last_exit hs hit (by rw [hi]; exact L)
end ER
