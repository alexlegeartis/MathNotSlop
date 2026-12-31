import LowExhaustion

namespace Bebeacua

/-- All four entries from each completed stage. No symmetry of p is
assumed: these are assertions that have been forced independently. -/
def Stage (k : ℕ) (p : Perm (order k)) (j : ℕ) : Prop :=
  ∀ t<j, Cell p (a k t) (highPartner k t) ∧
    Cell p (highPartner k t) (a k t) ∧
    Cell p (b k t) (lowPartner k t) ∧
    Cell p (lowPartner k t) (b k t)

theorem stage_zero (k : ℕ) (p : Perm (order k)) : Stage k p 0 := by
  intro t ht; omega

theorem stage_symm {k j : ℕ} {p : Perm (order k)} (h : Stage k p j) :
    Stage k p.symm j := by
  intro t ht
  obtain ⟨h1,h2,h3,h4⟩ := h t ht
  exact ⟨cell_symm.mp h2,cell_symm.mp h1,cell_symm.mp h4,cell_symm.mp h3⟩

/-- Indices not yet used by the earlier 4j forced entries. -/
def Remaining (k j r : ℕ) : Prop :=
  (1≤r ∧ r≤k-j) ∨ (a k j≤r ∧ r≤highPartner k j)

theorem remaining_not_earlier {k j t r : ℕ} (hj : j≤k) (ht : t<j)
    (hr : Remaining k j r) :
    r≠a k t ∧ r≠b k t ∧ r≠lowPartner k t ∧ r≠highPartner k t := by
  unfold Remaining a b lowPartner highPartner order at *
  omega

theorem endpoint_remaining {k j t : ℕ} (hj : j≤k) (ht : t<k) (hle : j≤t) :
    Remaining k j (a k t) ∧ Remaining k j (b k t) ∧
    Remaining k j (lowPartner k t) ∧ Remaining k j (highPartner k t) := by
  unfold Remaining a b lowPartner highPartner order
  omega

theorem fixed_remaining {k j : ℕ} (hj : j≤k) :
    Remaining k j (fixedPoint k) := by
  unfold Remaining a highPartner fixedPoint order
  omega

theorem remaining_upper {k j r : ℕ} (hj : j≤k) (hr : Remaining k j r) :
    r≤highPartner k j := by
  unfold Remaining a highPartner order at *
  omega

theorem remaining_low_upper {k j r : ℕ} (hj : j≤k)
    (hr : Remaining k j r) (hsmall : r≤k) : r≤k-j := by
  unfold Remaining a highPartner order at *
  omega

/-- The only indices outside the remaining interval union are endpoints
from earlier stages, in both rows and columns. -/
theorem removed_partition {k j r : ℕ} (hj : j≤k) (hr1 : 1≤r)
    (hr2 : r≤order k) (hn : ¬Remaining k j r) :
    ∃ t<j, r=a k t ∨ r=b k t ∨ r=lowPartner k t ∨ r=highPartner k t := by
  rcases row_partition hr1 hr2 with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩|⟨t,ht,rfl⟩|⟨t,ht,rfl⟩|rfl
  · have hlt : t<j := by
      by_contra! hle
      exact hn (endpoint_remaining hj ht hle).1
    exact ⟨t,hlt,Or.inl rfl⟩
  · have hlt : t<j := by
      by_contra! hle
      exact hn (endpoint_remaining hj ht hle).2.1
    exact ⟨t,hlt,Or.inr (Or.inl rfl)⟩
  · have hlt : t<j := by
      by_contra! hle
      exact hn (endpoint_remaining hj ht hle).2.2.1
    exact ⟨t,hlt,Or.inr (Or.inr (Or.inl rfl))⟩
  · have hlt : t<j := by
      by_contra! hle
      exact hn (endpoint_remaining hj ht hle).2.2.2
    exact ⟨t,hlt,Or.inr (Or.inr (Or.inr rfl))⟩
  · exact False.elim (hn (fixed_remaining hj))

/-- If the row remains, its occupied column must remain too:
a removed column has its unique row already forced. -/
theorem remaining_col {k j r c : ℕ} {p : Perm (order k)}
    (hj : j≤k) (hs : Stage k p j) (hr : Remaining k j r)
    (hc : Cell p r c) : Remaining k j c := by
  by_contra hn
  have hb := (cell_bounds hc).2
  obtain ⟨t,ht,h|h|h|h⟩ := removed_partition hj hb.1 hb.2 hn
  all_goals subst c
  · exact (remaining_not_earlier hj ht hr).2.2.2 (cell_col_unique hc (hs t ht).2.1)
  · exact (remaining_not_earlier hj ht hr).2.2.1 (cell_col_unique hc (hs t ht).2.2.2)
  · exact (remaining_not_earlier hj ht hr).2.1 (cell_col_unique hc (hs t ht).2.2.1)
  · exact (remaining_not_earlier hj ht hr).1 (cell_col_unique hc (hs t ht).1)

theorem sum_low_pair (k t : ℕ) (ht : t<k) :
    b k t+lowPartner k t=lowSum k t := by
  unfold b lowPartner lowSum; omega

theorem sum_high_pair (k t : ℕ) (ht : t<k) :
    a k t+highPartner k t=highSum k t := by
  unfold a highPartner highSum order; omega

theorem low_pair_distinct (k t : ℕ) (ht : t<k) : b k t≠lowPartner k t := by
  unfold b lowPartner; omega

theorem high_pair_distinct (k t : ℕ) (ht : t<k) : a k t≠highPartner k t := by
  unfold a highPartner order; omega

/-- Earlier low sums have each been exhausted by the two actual
entries of the corresponding pair. -/
theorem earlier_low_exhaust {k j t r c : ℕ} {p : Perm (order k)}
    (hp : HasTarget k p) (hj : j≤k) (hs : Stage k p j) (ht : t<j)
    (hr : Remaining k j r) (hc : Cell p r c) (he : r+c=lowSum k t) :
    False := by
  have htk : t<k := by omega
  have hsum := sum_low_pair k t htk
  have hhist : hist p (lowSum k t)=2 := (hp _).trans (targetHist_low k t htk)
  obtain h|h := two_cells_exhaust (hs t ht).2.2.1 (hs t ht).2.2.2 hc
    hsum (by omega) he (low_pair_distinct k t htk) hhist
  · exact (remaining_not_earlier hj ht hr).2.1 h
  · exact (remaining_not_earlier hj ht hr).2.2.1 h

theorem earlier_high_exhaust {k j t r c : ℕ} {p : Perm (order k)}
    (hp : HasTarget k p) (hj : j≤k) (hs : Stage k p j) (ht : t<j)
    (hr : Remaining k j r) (hc : Cell p r c) (he : r+c=highSum k t) :
    False := by
  have htk : t<k := by omega
  have hsum := sum_high_pair k t htk
  have hhist : hist p (highSum k t)=2 := (hp _).trans (targetHist_high k t htk)
  obtain h|h := two_cells_exhaust (hs t ht).1 (hs t ht).2.1 hc
    hsum (by omega) he (high_pair_distinct k t htk) hhist
  · exact (remaining_not_earlier hj ht hr).1 h
  · exact (remaining_not_earlier hj ht hr).2.2.2 h

/-- Exact residual support: remove the exhausted first j low sums and
first j high sums; the last singleton is adjacent to the high band. -/
theorem remaining_sum {k j r c : ℕ} {p : Perm (order k)}
    (hp : HasTarget k p) (hj : j≤k) (hs : Stage k p j)
    (hr : Remaining k j r) (hc : Cell p r c) :
    (lowSum k j≤r+c ∧ LowBand k (r+c)) ∨
    (highSum k j≤r+c ∧ r+c≤finalSum k) := by
  rcases cell_support hp hc with hl|hh|hf
  · left
    refine ⟨?_,hl⟩
    by_contra! hlt
    let t := r+c-(2*k+2)
    have ht : t<j := by unfold t; unfold LowBand lowSum at *; omega
    have he : r+c=lowSum k t := by unfold t; unfold LowBand lowSum at *; omega
    exact earlier_low_exhaust hp hj hs ht hr hc he
  · right
    refine ⟨?_,by unfold HighBand finalSum at *; omega⟩
    by_contra! hlt
    let t := r+c-(5*k+2)
    have ht : t<j := by unfold t; unfold HighBand highSum at *; omega
    have he : r+c=highSum k t := by unfold t; unfold HighBand highSum at *; omega
    exact earlier_high_exhaust hp hj hs ht hr hc he
  · right
    unfold highSum finalSum at *
    omega

/-- In row a, a low sum is impossible and the maximal available
column produces exactly the least remaining high sum. -/
theorem force_high_row {k j c : ℕ} {p : Perm (order k)}
    (hp : HasTarget k p) (hj : j<k) (hs : Stage k p j)
    (hc : Cell p (a k j) c) : c=highPartner k j := by
  have hle : j≤k := by omega
  have hr := (endpoint_remaining hle hj (Nat.le_refl j)).1
  have hcol := remaining_col hle hs hr hc
  rcases remaining_sum hp hle hs hr hc with ⟨hl,hm⟩|⟨hh,_⟩
  · have hcsmall : c≤k := by
      rcases low_cell_small hp hc hm with h|h
      · unfold a at h; omega
      · exact h
    have hcmax := remaining_low_upper hle hcol hcsmall
    unfold a lowSum at *
    omega
  · have hcmax := remaining_upper hle hcol
    unfold a highSum highPartner order at *
    omega

/-- The transpose is proved by applying the row argument to p⁻¹,
not by assuming p is symmetric. -/
theorem force_high_pair {k j : ℕ} {p : Perm (order k)}
    (hp : HasTarget k p) (hj : j<k) (hs : Stage k p j) :
    Cell p (a k j) (highPartner k j) ∧ Cell p (highPartner k j) (a k j) := by
  have hb := (endpoint_bounds k j hj).1
  obtain ⟨c,hc⟩ := cell_exists_row p hb.1 hb.2
  have he := force_high_row hp hj hs hc
  obtain ⟨d,hd⟩ := cell_exists_col p hb.1 hb.2
  have he' := force_high_row (hasTarget_symm hp) hj (stage_symm hs) (cell_symm.mp hd)
  exact ⟨he ▸ hc,he' ▸ hd⟩

/-- In row b=a+1, the just-forced pair removes the largest column
and exhausts both copies of the old least high sum. Hence only
the least remaining low sum can occur. -/
theorem force_low_row {k j c : ℕ} {p : Perm (order k)}
    (hp : HasTarget k p) (hj : j<k) (hs : Stage k p j)
    (hh1 : Cell p (a k j) (highPartner k j))
    (hh2 : Cell p (highPartner k j) (a k j))
    (hc : Cell p (b k j) c) : c=lowPartner k j := by
  have hle : j≤k := by omega
  have hr := (endpoint_remaining hle hj (Nat.le_refl j)).2.1
  have hcol := remaining_col hle hs hr hc
  have hneq : c≠highPartner k j := by
    intro he
    have h := cell_col_unique (he ▸ hc) hh1
    unfold a b at h; omega
  have hcmax := remaining_upper hle hcol
  rcases remaining_sum hp hle hs hr hc with ⟨hl,hm⟩|⟨hh,_⟩
  · have hcsmall : c≤k := by
      rcases low_cell_small hp hc hm with h|h
      · unfold b at h; omega
      · exact h
    have hcmax' := remaining_low_upper hle hcol hcsmall
    unfold b lowSum lowPartner at *
    omega
  · have he : b k j+c=highSum k j := by
      unfold b highSum highPartner order at *; omega
    have hsum := sum_high_pair k j hj
    have hhist : hist p (highSum k j)=2 := (hp _).trans (targetHist_high k j hj)
    rcases two_cells_exhaust hh1 hh2 hc hsum (by omega) he
        (high_pair_distinct k j hj) hhist with hh'|hh'
    · unfold a b at hh'; omega
    · unfold b highPartner order at hh'; omega

theorem force_low_pair {k j : ℕ} {p : Perm (order k)}
    (hp : HasTarget k p) (hj : j<k) (hs : Stage k p j)
    (hh1 : Cell p (a k j) (highPartner k j))
    (hh2 : Cell p (highPartner k j) (a k j)) :
    Cell p (b k j) (lowPartner k j) ∧ Cell p (lowPartner k j) (b k j) := by
  have hb := (endpoint_bounds k j hj).2.1
  obtain ⟨c,hc⟩ := cell_exists_row p hb.1 hb.2
  have he := force_low_row hp hj hs hh1 hh2 hc
  obtain ⟨d,hd⟩ := cell_exists_col p hb.1 hb.2
  have he' := force_low_row (hasTarget_symm hp) hj (stage_symm hs)
    (cell_symm.mp hh2) (cell_symm.mp hh1) (cell_symm.mp hd)
  exact ⟨he ▸ hc,he' ▸ hd⟩

/-- One complete alternating forced-entry stage. -/
theorem stage_succ {k j : ℕ} {p : Perm (order k)}
    (hp : HasTarget k p) (hj : j<k) (hs : Stage k p j) :
    Stage k p (j+1) := by
  obtain ⟨hh1,hh2⟩ := force_high_pair hp hj hs
  obtain ⟨hl1,hl2⟩ := force_low_pair hp hj hs hh1 hh2
  intro t ht
  by_cases h : t<j
  · exact hs t h
  · have he : t=j := by omega
    subst t
    exact ⟨hh1,hh2,hl1,hl2⟩

theorem stages {k : ℕ} {p : Perm (order k)} (hp : HasTarget k p) :
    ∀ j≤k, Stage k p j := by
  intro j
  induction j with
  | zero => intro _; exact stage_zero k p
  | succ j ih =>
    intro h
    exact stage_succ hp (by omega) (ih (by omega))

theorem final_fixed {k : ℕ} {p : Perm (order k)} (hp : HasTarget k p) :
    Cell p (fixedPoint k) (fixedPoint k) := by
  have hs := stages hp k (Nat.le_refl k)
  obtain ⟨c,hc⟩ := cell_exists_row p (r:=fixedPoint k)
    (by unfold fixedPoint; omega) (by unfold fixedPoint order; omega)
  have hc' := remaining_col (Nat.le_refl k) hs (fixed_remaining (Nat.le_refl k)) hc
  have he : c=fixedPoint k := by unfold Remaining a highPartner order fixedPoint at *; omega
  exact he ▸ hc

/-- Uniqueness among all permutations, including nonsymmetric ones. -/
theorem hasTarget_unique {k : ℕ} {p : Perm (order k)}
    (hp : HasTarget k p) : p=family k := by
  symm
  apply perm_ext_cell
  intro r c hc
  have hb := (cell_bounds hc).1
  have hs := stages hp k (Nat.le_refl k)
  rcases row_partition hb.1 hb.2 with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩|⟨t,ht,rfl⟩|⟨t,ht,rfl⟩|rfl
  · have he := cell_row_unique hc (family_cell_a k t ht)
    exact he.symm ▸ (hs t ht).1
  · have he := cell_row_unique hc (family_cell_b k t ht)
    exact he.symm ▸ (hs t ht).2.2.1
  · have he := cell_row_unique hc (family_cell_lo k t ht)
    exact he.symm ▸ (hs t ht).2.2.2
  · have he := cell_row_unique hc (family_cell_hi k t ht)
    exact he.symm ▸ (hs t ht).2.1
  · have he := cell_row_unique hc (family_cell_fixed k)
    exact he.symm ▸ final_fixed hp

theorem all_k_unique_target (k : ℕ) :
    ∃! p : Perm (order k), HasTarget k p :=
  ⟨family k,family_hist k,fun _ hp => hasTarget_unique hp⟩

theorem family_uniqueXray (k : ℕ) : UniqueXray (family k) := by
  intro q hq
  have h := (xray_eq_iff_hist q (family k)).mp hq
  exact hasTarget_unique (fun s => (h s).trans (family_hist k s))

#print axioms stage_succ
#print axioms hasTarget_unique
#print axioms all_k_unique_target
#print axioms family_uniqueXray
end Bebeacua
