import Reverse
namespace DK
open Set
lemma back_interval (A : Medium) (s t : ℕ) (y : ℤ) :
 back A alive s {y} t = ∅ ∨ ∃ l r : ℤ, l ≤ r ∧ y-(t:ℤ) ≤ l ∧ r ≤ y ∧
    back A alive s {y} t = Icc l r := by
 induction t with
 | zero => exact Or.inr ⟨y,y,le_rfl,by simp,le_rfl,by simp [back]⟩
 | succ t ih =>
   rw [back]
   rcases ih with h|⟨l,r,hlr,hl,hr,h⟩
   · left; rw [h,pred_empty]
   rw [h,pred_interval _ _ hlr]
   have h1 : hasR (A (s+t) (l-1)) ≤ 1 := by unfold hasR; split <;> omega
   have h2 : hasL (A (s+t) r) ≤ 1 := by unfold hasL; split <;> omega
   by_cases e : l-hasR (A (s+t) (l-1)) ≤ r-1+hasL (A (s+t) r)
   · exact Or.inr ⟨_,_,e,by omega,by omega,rfl⟩
   exact Or.inl (Icc_eq_empty_of_lt (lt_of_not_ge e))
lemma marginal (A : Medium) (s t : ℕ) {a j y : ℤ} (h : a<j) :
    (y ∈ run A alive s (Icc a j) t ∧ y ∉ run A alive s (Icc a (j-1)) t) ↔
    (j ∈ back (revA A s t) alive 0 {y} t ∧
     j-1 ∉ back (revA A s t) alive 0 {y} t) := by
  have aux (S : Set ℤ) : y ∈ run A alive s S t ↔
      ∃ x ∈ S, x ∈ back (revA A s t) alive 0 {y} t := by
    have u := dual A alive s t S {y}
    rw [reverse_anc] at u
    rw [show revK alive s t = alive by rfl] at u
    simpa [Set.Nonempty] using u
  rw [aux,aux]
  rcases back_interval (revA A s t) 0 t y with he|⟨l,r,_,_,_,he⟩
  · simp [he]
  rw [he]
  simp only [mem_Icc]
  constructor
  · rintro ⟨⟨x,hx,hy⟩,hn⟩
    have e : x = j := by
      by_contra e
      exact hn ⟨x,by omega,hy⟩
    have k : ¬(l≤j-1 ∧ j-1≤r) := fun hh => hn ⟨j-1,by omega,hh⟩
    exact ⟨by omega,k⟩
  · rintro ⟨hj,hn⟩
    refine ⟨⟨j,by omega,hj⟩,?_⟩
    rintro ⟨x,hx,hy⟩
    omega
lemma left_partition (A : Medium) (s t : ℕ) (y : ℤ) :
 (back A alive s {y} t).Nonempty ↔
 ∃! j : ℤ, j ∈ Icc (y-(t:ℤ)) y ∧ j ∈ back A alive s {y} t ∧ j-1 ∉ back A alive s {y} t := by
 rcases back_interval A s t y with h|⟨l,r,hlr,hl,hr,h⟩
 · simp [h,ExistsUnique]
 rw [h]
 constructor
 · intro _
   refine ⟨l,?_,?_⟩
   · simp only [mem_Icc]; omega
   · intro z hz; simp only [mem_Icc] at hz; omega
 · exact fun _ => ⟨l,le_rfl,hlr⟩
end DK
