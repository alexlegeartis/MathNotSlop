import GraphAlternating
open Set Function
open scoped BigOperators
namespace BinaryTwoBlock

def AvoidLanguage (P : Word→Prop) (p : Word) : Prop :=
  ∀ w,P w↔¬Contains w p

theorem flip_language {α : Type*} (G : Graph α) (p : Word)
    (h : AvoidLanguage (Readable (flipGraph G)) p) :
    AvoidLanguage (Readable G) (swap p) := by
  intro w
  rw [←flipReadable G w,h (swap w)]
  have he := contains_swap_iff w (swap p)
  rw [swap_swap] at he
  rw [he]

theorem finite_classification {α : Type*} [Fintype α] [Nonempty α] (G : Graph α) :
    Full G ∨ ∃ p,Pattern p ∧ AvoidLanguage (Readable G) p := by
  classical
  by_cases hn : Full G
  · exact Or.inl hn
  · right
    have hflip : ¬Full (flipGraph G) := fun hf=>hn (fun w=>(flipReadable G w).mp (hf (swap w)))
    by_cases hH : (H G).Nonempty
    · by_cases hR : (R G).Nonempty
      · by_cases hz0 : CrossZero G
        · obtain ⟨a,ha,h⟩ := crossZero_language hn hH hR hz0
          exact ⟨mixed a,⟨a,ha,Or.inr (Or.inl rfl)⟩,h⟩
        · by_cases hz1 : ∀ h∈H G,∀ z∈R G,G h z=true
          · have hz' : CrossZero (flipGraph G) := by
              intro x hx y hy
              rw [flip_H] at hx
              rw [flip_R] at hy
              simp [flipGraph,(cross_symmetric hn hy hx).symm.trans (hz1 y hy x hx)]
            have hh' : (H (flipGraph G)).Nonempty := by rwa [flip_H]
            have hr' : (R (flipGraph G)).Nonempty := by rwa [flip_R]
            obtain ⟨a,ha,h⟩ := crossZero_language hflip hh' hr' hz'
            exact ⟨swap (mixed a),⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩,flip_language G _ h⟩
          · unfold CrossZero at hz0
            push_neg at hz0 hz1
            obtain ⟨h,hh,z,hz,hc⟩ := hz0
            obtain ⟨h',hh',z',hz',hc'⟩ := hz1
            have he1 : G h z=true := by cases he : G h z <;> simp_all
            have he0 : G h' z'=false := by cases he : G h' z' <;> simp_all
            obtain ⟨b,a,ha,h⟩ := alternating_language hn hh hz he1 hh' hz' he0
            cases b
            · rw [altFrom_false] at h
              exact ⟨swap (alt a),⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩,h⟩
            · rw [altFrom_true] at h
              exact ⟨alt a,⟨a,ha,Or.inr (Or.inr (Or.inl rfl))⟩,h⟩
      · have hall : R (flipGraph G)=univ := by
          rw [flip_R]
          apply eq_univ_of_forall
          intro x
          rcases H_or_R G x with hx|hx
          · exact hx
          · exact False.elim (hR ⟨x,hx⟩)
        obtain ⟨a,ha,h⟩ := all_R_language hflip hall
        exact ⟨swap (run a),⟨a,ha,Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩,flip_language G _ h⟩
    · have hall : R G=univ := by
        apply eq_univ_of_forall
        intro x
        rcases H_or_R G x with hx|hx
        · exact False.elim (hH ⟨x,hx⟩)
        · exact hx
      obtain ⟨a,ha,h⟩ := all_R_language hn hall
      exact ⟨run a,⟨a,ha,Or.inl rfl⟩,h⟩

theorem unique_shortest_of_avoid {P : Word→Prop} {p w : Word} (h : AvoidLanguage P p)
    (hw : ShortestMissing P w) : w=p := by
  have hc : Contains w p := by by_contra hn; exact hw.1 ((h w).mpr hn)
  have hp : ¬P p := fun hp=>(h p).mp hp (contains_refl _)
  have hlen : p.length≤w.length := contains_length hc
  by_cases he : p.length=w.length
  · exact (contains_eq_of_length hc he).symm
  · exact False.elim (hp (hw.2 _ (lt_of_le_of_ne hlen he)))

theorem finite_shortest_classification {α : Type*} [Fintype α] [Nonempty α] {G : Graph α}
    {w : Word} (hw : ShortestMissing (Readable G) w) :
    Pattern w ∧ AvoidLanguage (Readable G) w := by
  rcases finite_classification G with hf|⟨p,hp,h⟩
  · exact False.elim (hw.1 (hf w))
  · rw [unique_shortest_of_avoid h hw]
    exact ⟨hp,h⟩

#print axioms finite_classification
#print axioms finite_shortest_classification
end BinaryTwoBlock
