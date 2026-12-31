import XrayBasics

open Finset
namespace Bebeacua

def order (k : ℕ) := 4*k+1
def a (k j : ℕ) := k+1+2*j
def b (k j : ℕ) := k+2+2*j
def lowPartner (k j : ℕ) := k-j
def highPartner (k j : ℕ) := order k-j
def fixedPoint (k : ℕ) := 3*k+1
def lowSum (k j : ℕ) := 2*k+2+j
def highSum (k j : ℕ) := 5*k+2+j
def finalSum (k : ℕ) := 6*k+2

def LowBand (k s : ℕ) : Prop := 2*k+2≤s ∧ s≤3*k+1
def HighBand (k s : ℕ) : Prop := 5*k+2≤s ∧ s≤6*k+1

instance (k s : ℕ) : Decidable (LowBand k s) := by unfold LowBand; infer_instance
instance (k s : ℕ) : Decidable (HighBand k s) := by unfold HighBand; infer_instance

/-- Exact h_s of the note, zero also outside the matrix's possible sums. -/
def targetHist (k s : ℕ) : ℕ :=
  if LowBand k s ∨ HighBand k s then 2
  else if s=finalSum k then 1 else 0

theorem lowSum_mem (k j : ℕ) (hj : j<k) : LowBand k (lowSum k j) := by
  unfold LowBand lowSum; omega

theorem highSum_mem (k j : ℕ) (hj : j<k) : HighBand k (highSum k j) := by
  unfold HighBand highSum; omega

@[simp] theorem targetHist_low (k j : ℕ) (hj : j<k) :
    targetHist k (lowSum k j)=2 := if_pos (Or.inl (lowSum_mem k j hj))

@[simp] theorem targetHist_high (k j : ℕ) (hj : j<k) :
    targetHist k (highSum k j)=2 := if_pos (Or.inr (highSum_mem k j hj))

@[simp] theorem targetHist_final (k : ℕ) : targetHist k (finalSum k)=1 := by
  simp only [targetHist]
  have hl : ¬ LowBand k (finalSum k) := by unfold LowBand finalSum; omega
  have hh : ¬ HighBand k (finalSum k) := by unfold HighBand finalSum; omega
  simp [hl,hh]

theorem targetHist_pos_iff (k s : ℕ) :
    0<targetHist k s ↔ LowBand k s ∨ HighBand k s ∨ s=finalSum k := by
  unfold targetHist
  split_ifs with h h' <;> simp_all
  exact h.imp id Or.inl

/-- Explicit transposition endpoints, exhaustive without overlap. -/
theorem row_partition {k r : ℕ} (h1 : 1≤r) (h2 : r≤order k) :
    (∃ j<k, r=a k j) ∨ (∃ j<k, r=b k j) ∨
    (∃ j<k, r=lowPartner k j) ∨ (∃ j<k, r=highPartner k j) ∨
    r=fixedPoint k := by
  unfold a b lowPartner highPartner fixedPoint order at *
  by_cases hl : r≤k
  · exact Or.inr (Or.inr (Or.inl ⟨k-r,by omega,by omega⟩))
  by_cases hh : 3*k+1<r
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨4*k+1-r,by omega,by omega⟩)))
  by_cases hf : r=3*k+1
  · exact Or.inr (Or.inr (Or.inr (Or.inr hf)))
  by_cases he : (r-(k+1))%2=0
  · exact Or.inl ⟨(r-(k+1))/2,by omega,by omega⟩
  · exact Or.inr (Or.inl ⟨(r-(k+1))/2,by omega,by omega⟩)

/-- Computable explicit involution. Off the allowed index interval the
value is immaterial. On [1,4k+1] the following arithmetic realizes
exactly the printed transpositions and fixed point. -/
def familyVal (k r : ℕ) : ℕ :=
  if r≤k then b k (k-r)
  else if fixedPoint k<r then a k (order k-r)
  else if r=fixedPoint k then r
  else if (r-(k+1))%2=0 then highPartner k ((r-(k+1))/2)
  else lowPartner k ((r-(k+1))/2)

@[simp] theorem value_a (k j : ℕ) (hj : j<k) :
    familyVal k (a k j)=highPartner k j := by
  unfold familyVal a b highPartner lowPartner fixedPoint order
  split_ifs <;> omega

@[simp] theorem value_b (k j : ℕ) (hj : j<k) :
    familyVal k (b k j)=lowPartner k j := by
  unfold familyVal a b highPartner lowPartner fixedPoint order
  split_ifs <;> omega

@[simp] theorem value_lo (k j : ℕ) (hj : j<k) :
    familyVal k (lowPartner k j)=b k j := by
  unfold familyVal a b highPartner lowPartner fixedPoint order
  split_ifs <;> omega

@[simp] theorem value_hi (k j : ℕ) (hj : j<k) :
    familyVal k (highPartner k j)=a k j := by
  unfold familyVal a b highPartner lowPartner fixedPoint order
  split_ifs <;> omega

@[simp] theorem value_fixed (k : ℕ) :
    familyVal k (fixedPoint k)=fixedPoint k := by
  unfold familyVal a b highPartner lowPartner fixedPoint order
  split_ifs <;> omega

theorem endpoint_bounds (k j : ℕ) (hj : j<k) :
    (1≤a k j ∧ a k j≤order k) ∧
    (1≤b k j ∧ b k j≤order k) ∧
    (1≤lowPartner k j ∧ lowPartner k j≤order k) ∧
    (1≤highPartner k j ∧ highPartner k j≤order k) := by
  unfold a b lowPartner highPartner order; omega

theorem familyVal_bounds {k r : ℕ} (h1 : 1≤r) (h2 : r≤order k) :
    1≤familyVal k r ∧ familyVal k r≤order k := by
  rcases row_partition h1 h2 with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩|rfl
  · rw [value_a k j hj]; exact (endpoint_bounds k j hj).2.2.2
  · rw [value_b k j hj]; exact (endpoint_bounds k j hj).2.2.1
  · rw [value_lo k j hj]; exact (endpoint_bounds k j hj).2.1
  · rw [value_hi k j hj]; exact (endpoint_bounds k j hj).1
  · rw [value_fixed]; exact ⟨h1,h2⟩

theorem familyVal_invol {k r : ℕ} (h1 : 1≤r) (h2 : r≤order k) :
    familyVal k (familyVal k r)=r := by
  rcases row_partition h1 h2 with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩|rfl
  · rw [value_a k j hj,value_hi k j hj]
  · rw [value_b k j hj,value_lo k j hj]
  · rw [value_lo k j hj,value_b k j hj]
  · rw [value_hi k j hj,value_a k j hj]
  · simp

def familyMap (k : ℕ) (x : Row (order k)) : Row (order k) :=
  mkRow (order k) (familyVal k x.val)
    (familyVal_bounds (row_bounds x).1 (row_bounds x).2).1
    (familyVal_bounds (row_bounds x).1 (row_bounds x).2).2

def family (k : ℕ) : Perm (order k) where
  toFun := familyMap k
  invFun := familyMap k
  left_inv := fun r => Subtype.ext (familyVal_invol (row_bounds r).1 (row_bounds r).2)
  right_inv := fun r => Subtype.ext (familyVal_invol (row_bounds r).1 (row_bounds r).2)

@[simp] theorem family_apply_val (k : ℕ) (r : Row (order k)) :
    (family k r).val=familyVal k r.val := rfl

theorem family_cell (k r : ℕ) (h1 : 1≤r) (h2 : r≤order k) :
    Cell (family k) r (familyVal k r) := ⟨mkRow (order k) r h1 h2,rfl,rfl⟩

theorem family_cell_a (k j : ℕ) (hj : j<k) :
    Cell (family k) (a k j) (highPartner k j) := by
  rw [← value_a k j hj]
  exact family_cell k _ (endpoint_bounds k j hj).1.1 (endpoint_bounds k j hj).1.2

theorem family_cell_b (k j : ℕ) (hj : j<k) :
    Cell (family k) (b k j) (lowPartner k j) := by
  rw [← value_b k j hj]
  exact family_cell k _ (endpoint_bounds k j hj).2.1.1 (endpoint_bounds k j hj).2.1.2

theorem family_cell_lo (k j : ℕ) (hj : j<k) :
    Cell (family k) (lowPartner k j) (b k j) := by
  rw [← value_lo k j hj]
  exact family_cell k _ (endpoint_bounds k j hj).2.2.1.1 (endpoint_bounds k j hj).2.2.1.2

theorem family_cell_hi (k j : ℕ) (hj : j<k) :
    Cell (family k) (highPartner k j) (a k j) := by
  rw [← value_hi k j hj]
  exact family_cell k _ (endpoint_bounds k j hj).2.2.2.1 (endpoint_bounds k j hj).2.2.2.2

theorem family_cell_fixed (k : ℕ) :
    Cell (family k) (fixedPoint k) (fixedPoint k) := by
  have hc := family_cell k (fixedPoint k) (by unfold fixedPoint; omega) (by unfold fixedPoint order; omega)
  simpa only [value_fixed] using hc

theorem family_sum_a (k j : ℕ) (hj : j<k) {r : Row (order k)} (hr : r.val=a k j) :
    antiSum (family k) r=highSum k j := by
  simp only [antiSum,family_apply_val,hr,value_a k j hj]
  unfold a highPartner highSum order; omega

theorem family_sum_b (k j : ℕ) (hj : j<k) {r : Row (order k)} (hr : r.val=b k j) :
    antiSum (family k) r=lowSum k j := by
  simp only [antiSum,family_apply_val,hr,value_b k j hj]
  unfold b lowPartner lowSum; omega

theorem family_sum_lo (k j : ℕ) (hj : j<k) {r : Row (order k)} (hr : r.val=lowPartner k j) :
    antiSum (family k) r=lowSum k j := by
  simp only [antiSum,family_apply_val,hr,value_lo k j hj]
  unfold b lowPartner lowSum; omega

theorem family_sum_hi (k j : ℕ) (hj : j<k) {r : Row (order k)} (hr : r.val=highPartner k j) :
    antiSum (family k) r=highSum k j := by
  simp only [antiSum,family_apply_val,hr,value_hi k j hj]
  unfold a highPartner highSum order; omega

theorem family_sum_fixed (k : ℕ) {r : Row (order k)} (hr : r.val=fixedPoint k) :
    antiSum (family k) r=finalSum k := by
  simp only [antiSum,family_apply_val,hr,value_fixed]
  unfold finalSum fixedPoint; omega

/-- Every antidiagonal sum of the explicit family comes from one of
the two named rows at its corresponding stage, or the fixed point. -/
theorem family_sum_cases (k : ℕ) (r : Row (order k)) :
    (∃ j<k, (r.val=a k j ∨ r.val=highPartner k j) ∧ antiSum (family k) r=highSum k j) ∨
    (∃ j<k, (r.val=b k j ∨ r.val=lowPartner k j) ∧ antiSum (family k) r=lowSum k j) ∨
    (r.val=fixedPoint k ∧ antiSum (family k) r=finalSum k) := by
  rcases row_partition (row_bounds r).1 (row_bounds r).2 with
    ⟨j,hj,hr⟩|⟨j,hj,hr⟩|⟨j,hj,hr⟩|⟨j,hj,hr⟩|hr
  · exact Or.inl ⟨j,hj,Or.inl hr,family_sum_a k j hj hr⟩
  · exact Or.inr (Or.inl ⟨j,hj,Or.inl hr,family_sum_b k j hj hr⟩)
  · exact Or.inr (Or.inl ⟨j,hj,Or.inr hr,family_sum_lo k j hj hr⟩)
  · exact Or.inl ⟨j,hj,Or.inr hr,family_sum_hi k j hj hr⟩
  · exact Or.inr (Or.inr ⟨hr,family_sum_fixed k hr⟩)

/-- Every low sum has exactly its specified two rows. -/
theorem family_hist_low (k j : ℕ) (hj : j<k) :
    hist (family k) (lowSum k j)=2 := by
  let hb := (endpoint_bounds k j hj).2.1
  let hl := (endpoint_bounds k j hj).2.2.1
  let x := mkRow (order k) (b k j) hb.1 hb.2
  let y := mkRow (order k) (lowPartner k j) hl.1 hl.2
  have hxy : x≠y := by
    intro he
    have hv := congrArg Subtype.val he
    change b k j=lowPartner k j at hv
    unfold b lowPartner at hv; omega
  have he : sumRows (family k) (lowSum k j)={x,y} := by
    ext r
    simp only [mem_sumRows,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro hr
      rcases family_sum_cases k r with ⟨t,ht,htx,hs⟩|⟨t,ht,htx,hs⟩|⟨htx,hs⟩
      · unfold lowSum highSum at *; omega
      · have htj : t=j := by unfold lowSum at *; omega
        subst t
        exact htx.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
      · unfold lowSum finalSum at *; omega
    · rintro (rfl|rfl)
      · exact family_sum_b k j hj rfl
      · exact family_sum_lo k j hj rfl
  unfold hist
  rw [he]
  simp [hxy]

theorem family_hist_high (k j : ℕ) (hj : j<k) :
    hist (family k) (highSum k j)=2 := by
  let ha := (endpoint_bounds k j hj).1
  let hh := (endpoint_bounds k j hj).2.2.2
  let x := mkRow (order k) (a k j) ha.1 ha.2
  let y := mkRow (order k) (highPartner k j) hh.1 hh.2
  have hxy : x≠y := by
    intro he
    have hv := congrArg Subtype.val he
    change a k j=highPartner k j at hv
    unfold a highPartner order at hv; omega
  have he : sumRows (family k) (highSum k j)={x,y} := by
    ext r
    simp only [mem_sumRows,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro hr
      rcases family_sum_cases k r with ⟨t,ht,htx,hs⟩|⟨t,ht,htx,hs⟩|⟨htx,hs⟩
      · have htj : t=j := by unfold highSum at *; omega
        subst t
        exact htx.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
      · unfold lowSum highSum at *; omega
      · unfold highSum finalSum at *; omega
    · rintro (rfl|rfl)
      · exact family_sum_a k j hj rfl
      · exact family_sum_hi k j hj rfl
  unfold hist
  rw [he]
  simp [hxy]

theorem family_hist_final (k : ℕ) :
    hist (family k) (finalSum k)=1 := by
  let x := mkRow (order k) (fixedPoint k)
    (by unfold fixedPoint; omega) (by unfold fixedPoint order; omega)
  have he : sumRows (family k) (finalSum k)={x} := by
    ext r
    simp only [mem_sumRows,Finset.mem_singleton]
    constructor
    · intro hr
      rcases family_sum_cases k r with ⟨t,ht,htx,hs⟩|⟨t,ht,htx,hs⟩|⟨htx,hs⟩
      · unfold highSum finalSum at *; omega
      · unfold lowSum finalSum at *; omega
      · exact Subtype.ext htx
    · rintro rfl
      exact family_sum_fixed k rfl
  simp [hist,he]

/-- Full all-sums histogram of the explicit permutation, including zero
outside both bands and the final antidiagonal. -/
theorem family_hist (k s : ℕ) : hist (family k) s=targetHist k s := by
  by_cases hl : LowBand k s
  · have hs : s=lowSum k (s-(2*k+2)) := by unfold LowBand lowSum at *; omega
    have hj : s-(2*k+2)<k := by unfold LowBand at hl; omega
    rw [hs, family_hist_low _ _ hj,targetHist_low _ _ hj]
  by_cases hh : HighBand k s
  · have hs : s=highSum k (s-(5*k+2)) := by unfold HighBand highSum at *; omega
    have hj : s-(5*k+2)<k := by unfold HighBand at hh; omega
    rw [hs,family_hist_high _ _ hj,targetHist_high _ _ hj]
  by_cases hf : s=finalSum k
  · rw [hf,family_hist_final,targetHist_final]
  · simp only [targetHist,hl,hh,hf,false_or,if_false]
    unfold hist
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    have hs := mem_sumRows.mp hr
    rcases family_sum_cases k r with ⟨t,ht,_,hts⟩|⟨t,ht,_,hts⟩|⟨_,hts⟩
    · apply hh
      rw [← hs,hts]
      exact highSum_mem k t ht
    · apply hl
      rw [← hs,hts]
      exact lowSum_mem k t ht
    · exact hf (hs.symm.trans hts)

#print axioms familyVal_invol
#print axioms family
#print axioms family_hist
end Bebeacua
