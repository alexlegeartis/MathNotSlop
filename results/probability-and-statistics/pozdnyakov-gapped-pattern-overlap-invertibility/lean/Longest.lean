import ClassEquiv
import Mathlib.Data.Finset.Max
namespace Poz
noncomputable section
variable {A:Type*} [DecidableEq A]

/-- All lengths of suffixes equal to prefixes of P. -/
def Model.suffixLengths (m:Model A) (w:List A) : Finset ℕ := by
  classical
  exact (Finset.range (m.P.length+1)).filter (fun k=>k≤w.length ∧ At (m.P.take k) w (w.length-k))
lemma mem_suffixLengths {m:Model A} {w:List A} {k:ℕ} :
    k∈m.suffixLengths w ↔ k≤m.P.length ∧ k≤w.length ∧ At (m.P.take k) w (w.length-k) := by
  classical
  simp [Model.suffixLengths,Nat.lt_succ_iff]
lemma suffixLengths_nonempty (m:Model A) (w:List A) : (m.suffixLengths w).Nonempty := by
  refine ⟨0,mem_suffixLengths.mpr ⟨Nat.zero_le _,Nat.zero_le _,?_⟩⟩
  simp [At]

def Model.longestSuffix (m:Model A) (w:List A) : ℕ := (m.suffixLengths w).max' (suffixLengths_nonempty m w)
lemma longest_mem (m:Model A) (w:List A) : m.longestSuffix w∈m.suffixLengths w :=
  Finset.max'_mem _ _
lemma longest_bound {m:Model A} {w:List A} {k:ℕ} (h:k∈m.suffixLengths w) : k≤m.longestSuffix w :=
  Finset.le_max' _ _ h

/-- Recording all matching suffixes is exactly recording the longest one. -/
theorem refined_mark_longest (m:Model A) (w:List A) (i:ℕ) :
    m.mark true w i ↔ (∃ a,At m.P w a ∧ a≤i ∧ i<a+m.P.length) ∨
     w.length-m.S.length≤i ∨ w.length-m.longestSuffix w≤i := by
  constructor
  · intro h
    rcases h with h|h|⟨_,k,hk,hkw,hq,hi⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ((Nat.sub_le_sub_left (longest_bound (mem_suffixLengths.mpr ⟨hk,hkw,hq⟩)) _).trans hi))
  · intro h
    rcases h with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨hk,hkw,hq⟩:=mem_suffixLengths.mp (longest_mem m w)
      exact Or.inr (Or.inr ⟨rfl,m.longestSuffix w,hk,hkw,hq,h⟩)

/-- The source's singular phrase, 'same prefix of P as their suffix', can
be implemented by equality of the longest matching lengths. Shorter matches
are determined by the letters of this common longest suffix. -/
theorem suffixLengths_eq_iff_longest {m:Model A} {u v:List A} :
    m.suffixLengths u=m.suffixLengths v ↔ m.longestSuffix u=m.longestSuffix v := by
  constructor
  · intro h
    exact le_antisymm (longest_bound (by rw [←h]; exact longest_mem m u))
      (longest_bound (by rw [h]; exact longest_mem m v))
  · intro he
    have transfer (u v:List A) (he:m.longestSuffix u=m.longestSuffix v) {k:ℕ}
        (h:k∈m.suffixLengths u) : k∈m.suffixLengths v := by
      let K:=m.longestSuffix u
      have hkK:k≤K:=longest_bound h
      obtain ⟨hk,hku,hq⟩:=mem_suffixLengths.mp h
      obtain ⟨hKP,hKu,hKq⟩:=mem_suffixLengths.mp (longest_mem m u)
      obtain ⟨hKP',hKv,hKvq⟩:=mem_suffixLengths.mp (longest_mem m v)
      change K=m.longestSuffix v at he
      change K≤m.P.length at hKP
      change K≤u.length at hKu
      change At (m.P.take K) u (u.length-K) at hKq
      rw [←he] at hKP' hKv hKvq
      have hlen:(m.P.take K).length=K:=List.length_take_of_le hKP
      have hlenk:(m.P.take k).length=k:=List.length_take_of_le hk
      have hInside:At (m.P.take k) (m.P.take K) (K-k) := by
        have H:=at_inside hKq hq (by omega) (by omega)
        rwa [show u.length-k-(u.length-K)=K-k by omega] at H
      have H:=at_trans hInside hKvq
      rw [show v.length-K+(K-k)=v.length-k by omega] at H
      exact mem_suffixLengths.mpr ⟨hk,hkK.trans hKv,H⟩
    ext k
    exact ⟨transfer u v he,transfer v u he.symm⟩
end
end Poz
