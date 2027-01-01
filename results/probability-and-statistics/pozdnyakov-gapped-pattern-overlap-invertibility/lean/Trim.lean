import Game
namespace Poz
noncomputable section
variable {A:Type*} [DecidableEq A] [Fintype A]

/-- The suffix state of length at most the maximum motif length. -/
def trimWord (m:Model A) (w:List A) : List A := w.drop (w.length-m.maxLen)
lemma trimWord_suffix (m:Model A) (w:List A) : trimWord m w <:+ w :=
  ⟨w.take (w.length-m.maxLen),List.take_append_drop _ _⟩
lemma trimWord_length (m:Model A) (w:List A) : (trimWord m w).length≤m.maxLen := by
  simp [trimWord]; omega
lemma trimWord_idem (m:Model A) (w:List A) : trimWord m (trimWord m w)=trimWord m w := by
  unfold trimWord at ⊢
  have h:=trimWord_length m w
  unfold trimWord at h
  rw [Nat.sub_eq_zero_of_le h,List.drop_zero]
lemma trimWord_live_iff {m:Model A} {w:List A} (hg:m.good w) : m.live (trimWord m w) ↔ m.live w := by
  constructor
  · intro hl u i hu hi
    have he:=hg u i hu hi
    have hlen:=hu.2.1
    have hmin:w.length-m.maxLen≤i:=by omega
    exact hl u (i-(w.length-m.maxLen)) hu (at_to_drop hi hmin)
  · intro hl
    exact live_of_factor hl (at_drop_self w _ (Nat.sub_le _ _))
lemma trimWord_append (m:Model A) (w:List A) (a:A) :
    trimWord m (w++[a])=trimWord m (trimWord m w++[a]) := by
  let k:=w.length-m.maxLen
  have hk:k≤w.length:=Nat.sub_le _ _
  have hlen:0<m.maxLen:=by unfold Model.maxLen; have :=m.Ppos; omega
  unfold trimWord
  rw [←List.drop_append_of_le_length hk]
  simp only [List.length_drop,List.length_append,List.length_singleton,List.drop_drop]
  congr 1
  omega

def trimHistory {m:Model A} (w:History m) : History m :=
  ⟨trimWord m w.val,good_of_suffix w.property (trimWord_suffix m w.val)⟩
lemma trimHistory_idem {m:Model A} (w:History m) : trimHistory (trimHistory w)=trimHistory w :=
  Subtype.ext (trimWord_idem m w.val)
lemma trimHistory_next {m:Model A} (w:History m) (a:A) :
    trimHistory (next w a)=trimHistory (next (trimHistory w) a) := by
  classical
  by_cases h:m.live w.val
  · have hh:m.live (trimHistory w).val:=(trimWord_live_iff w.property).mpr h
    rw [next_live h,next_live hh]
    exact Subtype.ext (trimWord_append m w.val a)
  · have hh:¬m.live (trimHistory w).val:=fun hl=>h ((trimWord_live_iff w.property).mp hl)
    have e:next w a=w := by simp [next,h]
    have e':next (trimHistory w) a=trimHistory w := by simp [next,hh]
    rw [e,e',trimHistory_idem]

lemma trim_finite {m:Model A} : (Set.range (@trimHistory A _ _ m)).Finite := by
  have h: {w:List A | w.length≤m.maxLen}.Finite := shortFinite _
  have hf: {w:History m | w.val.length≤m.maxLen}.Finite := by
    change (Subtype.val ⁻¹' {w:List A | w.length≤m.maxLen}).Finite
    exact h.preimage (Set.injOn_of_injective Subtype.val_injective)
  apply hf.subset
  rintro _ ⟨w,rfl⟩
  exact trimWord_length m w.val

end
end Poz
