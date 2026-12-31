import Family

open Finset BigOperators
namespace Bebeacua

def HasTarget (k : ℕ) (p : Perm (order k)) : Prop :=
  ∀ s, hist p s=targetHist k s

theorem hasTarget_symm {k : ℕ} {p : Perm (order k)} (hp : HasTarget k p) :
    HasTarget k p.symm := by
  intro s
  rw [hist_symm,hp]

theorem cell_support {k r c : ℕ} {p : Perm (order k)}
    (hp : HasTarget k p) (hc : Cell p r c) :
    LowBand k (r+c) ∨ HighBand k (r+c) ∨ r+c=finalSum k := by
  have hh := hist_pos_cell hc
  rw [hp] at hh
  exact (targetHist_pos_iff _ _).mp hh

theorem small_row_low {k r c : ℕ} {p : Perm (order k)}
    (hp : HasTarget k p) (hc : Cell p r c) (hr : r≤k) :
    LowBand k (r+c) := by
  have hb := (cell_bounds hc).2.2
  rcases cell_support hp hc with hl|hh|hf
  · exact hl
  · unfold HighBand order at *; omega
  · unfold finalSum order at *; omega

theorem small_col_low {k r c : ℕ} {p : Perm (order k)}
    (hp : HasTarget k p) (hc : Cell p r c) (hcol : c≤k) :
    LowBand k (r+c) := by
  have h := small_row_low (hasTarget_symm hp) (cell_symm.mp hc) hcol
  simpa [Nat.add_comm] using h

theorem no_small_small {k r c : ℕ} {p : Perm (order k)}
    (hp : HasTarget k p) (hc : Cell p r c) (hr : r≤k) (hq : c≤k) :
    False := by
  have h := small_row_low hp hc hr
  unfold LowBand at h; omega

def smallRows (k : ℕ) : Finset (Row (order k)) :=
  Finset.univ.filter (fun r => r.val≤k)

def smallEmbedding (k : ℕ) : Row k ↪ Row (order k) where
  toFun := fun r => mkRow (order k) r.val (row_bounds r).1 (by
    have h := (row_bounds r).2
    unfold order; omega)
  inj' := fun x y h => Subtype.ext (congrArg (fun r : Row (order k) => r.val) h)

theorem smallRows_card (k : ℕ) : (smallRows k).card=k := by
  have he : (Finset.univ : Finset (Row k)).map (smallEmbedding k)=smallRows k := by
    ext x
    simp only [Finset.mem_map,Finset.mem_univ,true_and,smallRows,Finset.mem_filter]
    constructor
    · rintro ⟨r,rfl⟩
      exact (row_bounds r).2
    · intro hx
      exact ⟨mkRow k x.val (row_bounds x).1 hx,Subtype.ext rfl⟩
  rw [← he,Finset.card_map,Finset.card_univ,Fintype.card_coe,Nat.card_Icc]
  omega

@[simp] theorem mem_smallRows {k : ℕ} {r : Row (order k)} :
    r∈smallRows k ↔ r.val≤k := by simp [smallRows]

def preSmallRows (k : ℕ) (p : Perm (order k)) : Finset (Row (order k)) :=
  (smallRows k).map p.symm.toEmbedding

@[simp] theorem mem_preSmallRows {k : ℕ} {p : Perm (order k)} {r : Row (order k)} :
    r∈preSmallRows k p ↔ (p r).val≤k := by
  simp only [preSmallRows,Finset.mem_map,mem_smallRows,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa using hx
  · intro h
    exact ⟨p r,h,by simp⟩

theorem preSmallRows_card (k : ℕ) (p : Perm (order k)) :
    (preSmallRows k p).card=k := by
  simp [preSmallRows,smallRows_card]

def lowRows (k : ℕ) (p : Perm (order k)) : Finset (Row (order k)) :=
  Finset.univ.filter (fun r => LowBand k (antiSum p r))

@[simp] theorem mem_lowRows {k : ℕ} {p : Perm (order k)} {r : Row (order k)} :
    r∈lowRows k p ↔ LowBand k (antiSum p r) := by simp [lowRows]

/-- Count actual low-band permutation cells by partitioning by their
antidiagonals, with no symmetry hypothesis on p. -/
theorem lowRows_card {k : ℕ} {p : Perm (order k)} (hp : HasTarget k p) :
    (lowRows k p).card=2*k := by
  let t : Finset ℕ := Finset.Icc (2*k+2) (3*k+1)
  have he : (Finset.univ.filter (fun r => antiSum p r ∈ t))=lowRows k p := by
    ext r
    simp [t,LowBand]
  have hs : (∑ s ∈ t, hist p s)=(lowRows k p).card := by
    unfold hist sumRows
    rw [Finset.sum_card_fiberwise_eq_card_filter,he]
  have hc : ∀ s∈t, hist p s=2 := by
    intro s hs
    have hl : LowBand k s := by simpa [t,LowBand] using hs
    rw [hp]
    exact if_pos (Or.inl hl)
  rw [Finset.sum_const_nat hc] at hs
  have ht : t.card=k := by
    simp [t,Nat.card_Icc]; omega
  rw [ht] at hs
  omega

theorem small_disjoint_preSmall {k : ℕ} {p : Perm (order k)} (hp : HasTarget k p) :
    Disjoint (smallRows k) (preSmallRows k p) := by
  apply Finset.disjoint_left.mpr
  intro r h1 h2
  exact no_small_small hp ⟨r,rfl,rfl⟩ (mem_smallRows.mp h1) (mem_preSmallRows.mp h2)

theorem small_union_preSmall_subset {k : ℕ} {p : Perm (order k)} (hp : HasTarget k p) :
    smallRows k ∪ preSmallRows k p ⊆ lowRows k p := by
  intro r hr
  rw [mem_union] at hr
  rw [mem_lowRows]
  rcases hr with h|h
  · exact small_row_low hp ⟨r,rfl,rfl⟩ (mem_smallRows.mp h)
  · exact small_col_low hp ⟨r,rfl,rfl⟩ (mem_preSmallRows.mp h)

/-- The first k rows and first k columns, which are disjoint as
occupied cells, exhaust *all* 2k low-band cells. -/
theorem lowRows_eq {k : ℕ} {p : Perm (order k)} (hp : HasTarget k p) :
    lowRows k p=smallRows k ∪ preSmallRows k p := by
  symm
  apply Finset.eq_of_subset_of_card_le (small_union_preSmall_subset hp)
  rw [lowRows_card hp,Finset.card_union_of_disjoint (small_disjoint_preSmall hp),
    smallRows_card,preSmallRows_card]
  omega

/-- All low cells touch one of the first k rows or columns, even for
an arbitrary nonsymmetric permutation. -/
theorem low_cell_small {k r c : ℕ} {p : Perm (order k)} (hp : HasTarget k p)
    (hc : Cell p r c) (hl : LowBand k (r+c)) : r≤k ∨ c≤k := by
  obtain ⟨x,rfl,rfl⟩ := hc
  have hm : x∈lowRows k p := mem_lowRows.mpr hl
  rw [lowRows_eq hp,Finset.mem_union,mem_smallRows,mem_preSmallRows] at hm
  exact hm

#print axioms lowRows_card
#print axioms lowRows_eq
#print axioms low_cell_small
end Bebeacua
