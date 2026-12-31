import ProfileTheorem
open scoped BigOperators
open Finset Matrix
namespace CrossOddtown

def localPart {k : ℕ} (P Q : Part k) (B : PB P) : Finpartition B.1 :=
  Q.restrict (P.le B.2)

theorem mem_localPart_iff {k : ℕ} {P Q : Part k} (h : Q ≤ P) (B : PB P)
    (C : Finset (Fin k)) :
    C ∈ (localPart P Q B).parts ↔ C ∈ Q.parts ∧ C ⊆ B.1 := by
  classical
  change C ∈ (Q.parts.image (· ⊓ B.1)).erase ⊥ ↔ _
  constructor
  · intro hc
    obtain ⟨hne,hm⟩ := mem_erase.mp hc
    obtain ⟨D,hD,he⟩ := mem_image.mp hm
    obtain ⟨E,hE,hDE⟩ := h hD
    have hEB : E = B.1 := by
      obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr (by simpa using hne)
      have hd : a∈D ∧ a∈B.1 := by rw [← he] at ha; exact mem_inter.mp ha
      exact P.eq_of_mem_parts hE B.2 (hDE hd.1) hd.2
    have hsub : D ⊆ B.1 := by simpa [hEB] using hDE
    have heq : D = C := (inf_eq_left.mpr hsub).symm.trans he
    rw [← heq]
    exact ⟨hD,hsub⟩
  · rintro ⟨hC,hsub⟩
    exact mem_erase.mpr ⟨Q.ne_bot hC, mem_image.mpr ⟨C,hC,inf_eq_left.mpr hsub⟩⟩

def joinParts {k : ℕ} (P : Part k) (q : ∀ B : PB P, Finpartition B.1) : Part k :=
  P.bind (fun B hB => q ⟨B,hB⟩)

theorem joinParts_le {k : ℕ} (P : Part k) (q : ∀ B : PB P, Finpartition B.1) :
    joinParts P q ≤ P := by
  intro C hC
  obtain ⟨B,hB,hC⟩ := Finpartition.mem_bind.mp hC
  exact ⟨B,hB,(q ⟨B,hB⟩).le hC⟩

theorem local_join {k : ℕ} (P : Part k) (q : ∀ B : PB P, Finpartition B.1) (B : PB P) :
    localPart P (joinParts P q) B = q B := by
  ext C
  rw [mem_localPart_iff (joinParts_le P q)]
  constructor
  · rintro ⟨hC,hCB⟩
    obtain ⟨E,hE,hCE⟩ := Finpartition.mem_bind.mp hC
    obtain ⟨a,ha⟩ := (q ⟨E,hE⟩).nonempty_of_mem_parts hCE
    have hEB := P.eq_of_mem_parts hE B.2 ((q ⟨E,hE⟩).le hCE ha) (hCB ha)
    have hEQ : (⟨E,hE⟩ : PB P) = B := Subtype.ext hEB
    rwa [← hEQ]
  · intro hC
    exact ⟨Finpartition.mem_bind.mpr ⟨B.1,B.2,hC⟩,(q B).le hC⟩

theorem join_local {k : ℕ} {P Q : Part k} (h : Q≤P) :
    joinParts P (localPart P Q) = Q := by
  ext C
  constructor
  · intro hC
    obtain ⟨B,hB,hCB⟩ := Finpartition.mem_bind.mp hC
    exact (mem_localPart_iff h ⟨B,hB⟩ C).mp hCB |>.1
  · intro hC
    obtain ⟨B,hB,hsub⟩ := h hC
    exact Finpartition.mem_bind.mpr ⟨B,hB,(mem_localPart_iff h ⟨B,hB⟩ C).mpr ⟨hC,hsub⟩⟩

noncomputable def refinementEquiv {k : ℕ} (P : Part k) :
    {Q // Q ∈ lowerSet P} ≃ (∀ B : PB P, Finpartition B.1) where
  toFun Q := localPart P Q.1
  invFun q := ⟨joinParts P q,(mem_lowerSet _ _).mpr (joinParts_le P q)⟩
  left_inv Q := Subtype.ext (join_local ((mem_lowerSet _ _).mp Q.2))
  right_inv q := funext (local_join P q)

theorem card_join {k : ℕ} (P : Part k) (q : ∀ B : PB P, Finpartition B.1) :
    (joinParts P q).parts.card = ∑ B : PB P, (q B).parts.card := by
  exact Finpartition.card_bind _

theorem local_count_pos {k : ℕ} {P : Part k} (B : PB P) (q : Finpartition B.1) :
    0 < q.parts.card := card_pos.mpr (q.parts_nonempty (P.ne_bot B.2))

theorem local_count_le {k : ℕ} {P : Part k} (B : PB P) (q : Finpartition B.1) :
    q.parts.card ≤ B.1.card := q.card_parts_le_card

end CrossOddtown

