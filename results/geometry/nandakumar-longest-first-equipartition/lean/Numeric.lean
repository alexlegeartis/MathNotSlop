import Extrema
import RemTable
namespace GreedyCut
open Set
theorem quad_table_bound {x y : Pt} (h : quadTable x y) : lenSq x y≤229/9 := by
  rcases h with h|h|h|h|h|h|h|h <;> rw [h.2] <;> norm_num
theorem quad_table_unique {x y : Pt} (h : quadTable x y) (he : lenSq x y=229/9) :
    (x=E ∧ y=D) ∨ (x=D ∧ y=E) := by
  rcases h with h|h|h|h|h|h|h|h
  all_goals try (exfalso; linarith [h.2])
  simpa [E,D,or_comm] using h.1
theorem rem_table_bound {x y : Pt} (h : remTable x y) : lenSq x y≤173/9 := by
  rcases h with h|h|h|h <;> rw [h.2] <;> norm_num
theorem quad_bound {i j : Fin 4} {s t : ℝ} (h : admissible quad (20/3) i j s t) :
    lenSq (edge quad i s) (edge quad j t)≤229/9 :=
  vertex_bound quad_proper (fun _ _ _ _ h hp=>quad_table_bound (quad_pin_table h hp)) h
theorem rem_bound {i j : Fin 4} {s t : ℝ} (h : admissible rem (20/3) i j s t) :
    lenSq (edge rem i s) (edge rem j t)≤173/9 :=
  vertex_bound rem_proper (fun _ _ _ _ h hp=>rem_table_bound (rem_pin_table h hp)) h
theorem greedy_first_longest : isLongest quad (20/3) 1 3 (1/3) 0 := by
  refine ⟨greedy_first_adm,?_⟩
  intro i j s t h
  rw [greedy_first_pts.1,greedy_first_pts.2,greedy_first_length]
  exact quad_bound h
theorem greedy_second_longest : isLongest rem (20/3) 1 3 0 (1/3) := by
  refine ⟨greedy_second_adm,?_⟩
  intro i j s t h
  rw [greedy_second_pts.1,greedy_second_pts.2,greedy_second_length]
  exact rem_bound h
theorem greedy_first_unique {i j : Fin 4} {s t : ℝ} (h : isLongest quad (20/3) i j s t) :
    lenSq (edge quad i s) (edge quad j t)=229/9 ∧
    ((edge quad i s=E ∧ edge quad j t=D) ∨ (edge quad i s=D ∧ edge quad j t=E)) := by
  have H := h.2 1 3 (1/3) 0 greedy_first_adm
  rw [greedy_first_pts.1,greedy_first_pts.2,greedy_first_length] at H
  have he := le_antisymm (quad_bound h.1) H
  exact ⟨he,quad_table_unique (quad_pin_table h.1 (longest_pinned quad_proper h)) he⟩
theorem numeric_loss {i j k l : Fin 4} {s t u w : ℝ}
    (h : isLongest quad (20/3) i j s t) (h' : admissible rem (20/3) k l u w) :
    Real.sqrt (lenSq (edge quad i s) (edge quad j t)) +
       Real.sqrt (lenSq (edge rem k u) (edge rem l w)) <
       Real.sqrt (lenSq C X) + Real.sqrt (lenSq C Y) := by
  rw [(greedy_first_unique h).1,alt_first_length,alt_second_length]
  linarith [Real.sqrt_le_sqrt (rem_bound h'), strict_gain]
end GreedyCut
