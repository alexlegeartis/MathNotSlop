module
public import Compress
public import Layer
@[expose] public section
open Set Finset
namespace DH
namespace Run
variable {L : Segment→ℕ} {lam : ℝ} (R : Run L lam)

def SeedBefore (N : ℕ) : Prop := ∀ v, N<v.level → R.seed v=none

theorem clear_of_seed_before {N : ℕ} (hN : R.SeedBefore N) {s : Segment} (hs : N≤s.stage) :
    R.Clear s := by
  intro k h0 hk
  apply hN
  rw [atP_eq _ hk.le,point_inner L s h0 hk]
  change N<s.stage+1
  omega

noncomputable def terminal_model (hL : ∀ s,2≤L s) {N : ℕ} (hN : R.SeedBefore N) :
    TerminalModel lam N where
  lam_ge := R.rate_ge
  time := fun t=>R.time (.inl t)
  color := fun t=>R.color (.inl t)
  raw := R.raw
  raw_pos := R.raw_pos hL
  time_nonneg := fun t=>R.nonneg _
  finite_early := by
    intro z
    exact (R.finite_early z).preimage Sum.inl_injective.injOn
  bounds := fun s hs=>R.segment_bounds hL (R.clear_of_seed_before hN hs)
  predecessor := by
    intro t ht
    apply R.compressed_pred hL (hN (.inl t) ht)
    intro s hs
    apply R.clear_of_seed_before hN
    rcases hs with he|he
    · rw [←he] at ht
      cases s <;> simp [Segment.start,Segment.stage,mainTerm,term] at ht ⊢ <;> omega
    · rw [←he] at ht
      cases s <;> simp [Segment.stop,Segment.stage,mainTerm,term] at ht ⊢ <;> omega

theorem has_seed_bound : ∃ N,R.SeedBefore N := by
  classical
  let S:=R.seed_finite.toFinset.image (Vertex.level (L:=L))
  let N:=S.sup id
  refine ⟨N,?_⟩
  intro v hv
  by_contra hn
  have hm : v.level∈S := Finset.mem_image.mpr ⟨v,by simpa using hn,rfl⟩
  have hb : v.level≤N := Finset.le_sup (f:=id) hm
  omega

#print axioms DH.Run.terminal_model
#print axioms DH.Run.has_seed_bound
end Run
end DH
