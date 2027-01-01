import CubeBasics
open Finset
namespace Readdy
lemma single_new_star {r n : ℕ} {f g : String r n} (h : f ≤ g)
    (hc : starCount g = starCount f + 1) :
    ∃ i : Fin n, f i ≠ Symbol.star ∧ g = Function.update f i Symbol.star := by
  have hd : (stars g \ stars f).card = 1 := by
    rw [card_sdiff_of_subset (stars_mono h)]
    unfold starCount at hc
    omega
  obtain ⟨i,hi⟩ := card_eq_one.mp hd
  have hm := mem_sdiff.mp (show i ∈ stars g \ stars f by rw [hi]; simp)
  refine ⟨i, fun he => hm.2 ((mem_stars f i).mpr he), ?_⟩
  funext j
  by_cases hj : j = i
  · subst j; simpa using (mem_stars g i).mp hm.1
  rw [Function.update_of_ne hj]
  rcases (symbol_le_iff.mp (h j)) with he|he
  · exact he.symm
  by_cases hf : f j = Symbol.star
  · exact he.trans hf.symm
  have hmj : j ∈ stars g \ stars f := mem_sdiff.mpr
    ⟨(mem_stars g j).mpr he, fun h' => hf ((mem_stars f j).mp h')⟩
  rw [hi,mem_singleton] at hmj
  exact (hj hmj).elim
end Readdy
