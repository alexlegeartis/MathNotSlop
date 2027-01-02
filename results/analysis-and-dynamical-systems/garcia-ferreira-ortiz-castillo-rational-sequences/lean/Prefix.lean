import Mathlib.Data.List.Basic
namespace PrefixGate
abbrev W := List Bool
def Rel (d : ℕ) (u v : W) : Prop :=
  u = v ∨ ∃ p a b : W, u = p ++ (List.replicate d false ++ a) ∧ v = p ++ b
lemma join {d : ℕ} {u v w y : W} (h : Rel d u v) (g : Rel d w y) :
    Rel d (u ++ w) (v ++ y) := by
  rcases h with rfl | ⟨p,a,b,rfl,rfl⟩
  · rcases g with rfl | ⟨p,a,b,rfl,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨u ++ p,a,b,by simp,by simp⟩
  · exact Or.inr ⟨p,a ++ w,b ++ y,by simp,by simp⟩
lemma flat {d : ℕ} (f g : ℕ → W) (l : List ℕ)
    (h : ∀ t ∈ l, Rel d (f t) (g t)) : Rel d (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact Or.inl rfl
  | cons t l ih =>
    simp only [List.flatMap_cons]
    exact join (h t (by simp)) (ih (fun j hj => h j (by simp [hj])))
lemma zeros {d m : ℕ} (h : d ≤ m) (a b : W) :
    Rel d (List.replicate m false ++ a) b := by
  refine Or.inr ⟨[],List.replicate (m-d) false ++ a,b,?_,rfl⟩
  rw [List.nil_append,← List.append_assoc,← List.replicate_add,Nat.add_sub_of_le h]
def bit (w : W) (i : ℕ) := w[i]?.getD false
lemma matchCut {d : ℕ} {u v : W} (h : Rel d u v) (k : ℕ) :
    ∃ l, ∀ i < d, bit (u.take k) i = bit (v.take l) i := by
  rcases h with rfl | ⟨p,a,b,rfl,rfl⟩
  · exact ⟨k,fun _ _ => rfl⟩
  refine ⟨min k p.length,?_⟩
  intro i hi
  unfold bit
  by_cases hk : i < k
  · by_cases hp : i < p.length
    · simp [List.getElem?_take,Nat.lt_min,hk,hp,List.getElem?_append_left hp]
    · have hh : p.length ≤ i := Nat.le_of_not_gt hp
      have hl : i-p.length < (List.replicate d false).length := by simp; omega
      simp [List.getElem?_take,Nat.lt_min,hk,hp,List.getElem?_append_right hh,
        List.getElem?_append_left hl,List.getElem?_replicate,show i-p.length < d by omega]
  · simp [List.getElem?_take,Nat.lt_min,hk]
end PrefixGate
