module
public import Degree
@[expose] public section
open Set Finset
namespace DH

theorem point_injective {L : Segment→ℕ} (hL : ∀ s,2≤L s) (s : Segment) {j k : ℕ}
    (hj : j≤L s) (hk : k≤L s) (he : point L s j hj=point L s k hk) : j=k := by
  by_cases h0 : j=0
  · subst j
    rw [point_zero] at he
    rcases terminal_point he.symm with ⟨h,_⟩|⟨h,h'⟩
    · exact h.symm
    · exact False.elim (segment_distinct s h'.symm)
  · by_cases hlast : j=L s
    · subst j
      rw [point_last L hL] at he
      rcases terminal_point he.symm with ⟨h,h'⟩|⟨h,_⟩
      · exact False.elim (segment_distinct s h')
      · exact h.symm
    · have hlt : j<L s := by omega
      rw [point_inner L s (Nat.pos_of_ne_zero h0) hlt] at he
      have hh := point_inner_inv he.symm
      exact congrArg Prod.snd hh

theorem incident_unique_inner {L : Segment→ℕ} (hL : ∀ s,2≤L s) {p : Interior L}
    {v : Vertex L} {e f : Edge L}
    (he : Incident e (.inr p) v) (hf : Incident f (.inr p) v) : e=f := by
  rcases inner_incident p.property.1 p.property.2 he with ⟨helt,heq,hev⟩|⟨heq,hev⟩ <;>
    rcases inner_incident p.property.1 p.property.2 hf with ⟨hflt,hfq,hfv⟩|⟨hfq,hfv⟩
  · exact heq.trans hfq.symm
  · have hh := point_injective hL p.val.1 _ _ (hev.symm.trans hfv)
    omega
  · have hh := point_injective hL p.val.1 _ _ (hev.symm.trans hfv)
    omega
  · exact heq.trans hfq.symm

theorem edge_inner {L : Segment→ℕ} (hL : ∀ s,2≤L s) (e : Edge L) :
    (∃ p : Interior L,lo e=.inr p) ∨ ∃ p : Interior L,hi e=.inr p := by
  rcases e with ⟨s,k⟩
  by_cases hk : k.val=0
  · right
    have hh : k.val+1<L s := by have := hL s; omega
    exact ⟨_,point_inner L s (Nat.succ_pos _) hh⟩
  · left
    exact ⟨_,point_inner L s (Nat.pos_of_ne_zero hk) k.isLt⟩

theorem incident_unique {L : Segment→ℕ} (hL : ∀ s,2≤L s) {u v : Vertex L}
    {e f : Edge L} (he : Incident e u v) (hf : Incident f u v) : e=f := by
  rcases edge_inner hL e with ⟨p,hp⟩|⟨p,hp⟩ <;>
    rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [←h₁,hp] at hf
    exact incident_unique_inner hL (Or.inl ⟨hp,h₂⟩) hf
  · rw [←h₁,hp] at hf
    exact incident_unique_inner hL (Or.inl ⟨hp,h₂⟩) (incident_symm hf)
  · rw [←h₂,hp] at hf
    exact incident_unique_inner hL (Or.inr ⟨h₁,hp⟩) (incident_symm hf)
  · rw [←h₂,hp] at hf
    exact incident_unique_inner hL (Or.inr ⟨h₁,hp⟩) hf

theorem graph_countable (L : Segment→ℕ) : Countable (Vertex L) := inferInstance

#print axioms DH.incident_unique
#print axioms DH.graph_countable
end DH
