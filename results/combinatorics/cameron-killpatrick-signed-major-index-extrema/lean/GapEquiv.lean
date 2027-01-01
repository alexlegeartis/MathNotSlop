import Gaps
namespace SignedExtrema
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Gap index zero is upper slack; index j+1 is the gap at source position j+1. -/
abbrev GapVec (m n : ℕ) := Fin (n+1) → Fin (m+1)

def gapAt {m n : ℕ} (e : GapVec m n) (i : ℕ) : ℕ :=
  if hi : i < n then (e ⟨i+1,by omega⟩).val else 0

def gapSum {m n : ℕ} (e : GapVec m n) : ℕ := ∑ k, (e k).val
def gapWeight {m n : ℕ} (e : GapVec m n) : ℕ := ∑ k, k.val*(e k).val

theorem gapSum_eq {m n : ℕ} (e : GapVec m n) :
    gapSum e = (e 0).val + ∑ i ∈ Finset.range n, gapAt e i := by
  rw [gapSum,Fin.sum_univ_succ,← Fin.sum_univ_eq_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp [gapAt,i.isLt,Fin.succ]

theorem gapWeight_eq {m n : ℕ} (e : GapVec m n) :
    gapWeight e = ∑ i ∈ Finset.range n, (i+1)*gapAt e i := by
  rw [gapWeight,Fin.sum_univ_succ,← Fin.sum_univ_eq_sum_range]
  simp only [Fin.val_zero,zero_mul,zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  simp [gapAt,i.isLt,Fin.succ]

def makeGaps {m n : ℕ} (d : Decorated m n) : GapVec m n :=
  fun k =>
    if h : k.val=0 then ⟨m-hAt d.2 0,by omega⟩
    else ⟨hAt d.2 (k.val-1) - hAt d.2 k.val - descent d.1 (k.val-1),
      by have hh := hAt_le d.2 (k.val-1); omega⟩

@[simp] theorem makeGaps_zero {m n : ℕ} (d : Decorated m n) :
    (makeGaps d 0).val = m-hAt d.2 0 := by simp [makeGaps]

theorem makeGaps_at {m n : ℕ} (d : Decorated m n) {i : ℕ} (hi : i < n) :
    gapAt (makeGaps d) i = hAt d.2 i - hAt d.2 (i+1) - descent d.1 i := by
  simp [gapAt,hi,makeGaps]

theorem gap_reconstruct_aux {n : ℕ} {f g : ℕ → ℕ} (hend : g n=0)
    (hstep : ∀ i<n, g i = f i + g (i+1)) :
    ∀ i≤n, g i = suffix n f i := by
  have H : ∀ k i, i+k=n → g i = suffix n f i := by
    intro k
    induction k with
    | zero =>
      intro i hi
      simp at hi
      subst i
      rw [hend,suffix_end n f le_rfl]
    | succ k ih =>
      intro i hi
      have hin : i<n := by omega
      rw [hstep i hin, suffix_step n f hin,ih (i+1) (by omega)]
  intro i hi
  exact H (n-i) i (by omega)

theorem heights_reconstruct {m n : ℕ} (d : Decorated m n) (hc : gapCond d) {i : ℕ}
    (hi : i≤n) :
    hAt d.2 i = suffix n (fun j => descent d.1 j + gapAt (makeGaps d) j) i := by
  apply gap_reconstruct_aux (by simp [hAt]) ?_ i hi
  intro j hj
  rw [makeGaps_at d hj]
  have H := hc j hj
  omega

theorem makeGaps_mass {m n : ℕ} (d : Decorated m n) (hc : gapCond d) :
    dcount d.1 + gapSum (makeGaps d) = m := by
  have h := heights_reconstruct d hc (Nat.zero_le n)
  rw [suffix_zero,Finset.sum_add_distrib,← dcount] at h
  rw [gapSum_eq,makeGaps_zero]
  have hb := hAt_le d.2 0
  omega

theorem makeGaps_weight {m n : ℕ} (d : Decorated m n) (hc : gapCond d) :
    (∑ i : Fin n, (d.2 i).val) = major d.1 + gapWeight (makeGaps d) := by
  rw [sum_fin_hAt, gapWeight_eq]
  calc
    _ = ∑ i ∈ Finset.range n,
          suffix n (fun j => descent d.1 j + gapAt (makeGaps d) j) i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact heights_reconstruct d hc (Nat.le_of_lt (Finset.mem_range.mp hi))
    _ = _ := by
      rw [sum_suffix,major]
      simp_rw [Nat.mul_add,Finset.sum_add_distrib]

theorem gap_total {m n : ℕ} (w : Word n) (e : GapVec m n)
    (hm : dcount w + gapSum e = m) :
    (∑ j ∈ Finset.range n, (descent w j + gapAt e j)) = m - (e 0).val := by
  rw [gapSum_eq] at hm
  rw [Finset.sum_add_distrib,← dcount]
  omega

def unpackGaps {m n : ℕ} (w : Word n) (e : GapVec m n)
    (hm : dcount w + gapSum e=m) : Fin n → Fin (m+1) :=
  fun i => ⟨suffix n (fun j => descent w j+gapAt e j) i.val,by
    have hb := suffix_le_total n (fun j => descent w j+gapAt e j) i.val
    rw [gap_total w e hm] at hb
    omega⟩

theorem unpack_at {m n : ℕ} (w : Word n) (e : GapVec m n)
    (hm : dcount w + gapSum e=m) (i : ℕ) :
    hAt (unpackGaps w e hm) i = suffix n (fun j => descent w j+gapAt e j) i := by
  by_cases hi : i<n
  · simp [hAt,hi,unpackGaps]
  · rw [hAt,dif_neg hi,suffix_end n _ (by omega)]

theorem unpack_gapCond {m n : ℕ} (w : Word n) (e : GapVec m n)
    (hm : dcount w + gapSum e=m) : gapCond (w,unpackGaps w e hm) := by
  intro i hi
  simp only [Prod.fst,Prod.snd,unpack_at]
  rw [suffix_step n _ hi]
  omega

theorem unpack_makeGaps {m n : ℕ} (d : Decorated m n) (hc : gapCond d) :
    unpackGaps d.1 (makeGaps d) (makeGaps_mass d hc) = d.2 := by
  funext i
  apply Fin.ext
  have h := heights_reconstruct d hc (Nat.le_of_lt i.isLt)
  simpa [unpackGaps,hAt,i.isLt] using h.symm

theorem makeGaps_unpack {m n : ℕ} (w : Word n) (e : GapVec m n)
    (hm : dcount w + gapSum e=m) : makeGaps (w,unpackGaps w e hm) = e := by
  funext k
  apply Fin.ext
  cases k using Fin.cases with
  | zero =>
    rw [makeGaps_zero,Prod.snd,unpack_at,suffix_zero,gap_total w e hm]
    have h : (e 0).val ≤ m := Nat.le_of_lt_succ (e 0).isLt
    omega
  | succ k =>
    have hi := k.isLt
    have h := makeGaps_at (w,unpackGaps w e hm) hi
    simp only [Prod.fst,Prod.snd,unpack_at] at h
    rw [suffix_step n _ hi] at h
    have he : gapAt e k.val = (e k.succ).val := by simp [gapAt,hi,Fin.succ]
    rw [he] at h
    have hmk : gapAt (makeGaps (w,unpackGaps w e hm)) k.val =
        (makeGaps (w,unpackGaps w e hm) k.succ).val := by simp [gapAt,hi,Fin.succ]
    rw [hmk] at h
    omega

def gapEquiv (m n : ℕ) (w : Word n) :
    {g : Fin n → Fin (m+1) // gapCond (w,g)} ≃
    {e : GapVec m n // dcount w + gapSum e=m} where
  toFun g := ⟨makeGaps (w,g.val),makeGaps_mass (w,g.val) g.property⟩
  invFun e := ⟨unpackGaps w e.val e.property,unpack_gapCond w e.val e.property⟩
  left_inv g := Subtype.ext (unpack_makeGaps (w,g.val) g.property)
  right_inv e := Subtype.ext (makeGaps_unpack w e.val e.property)

/-- The complete source bijection, with avoidance as well as gap restriction. -/
def admissibleHistEquiv (S : Finset Pattern) (m n : ℕ) :
    {h : History m n // good S (List.ofFn h)} ≃
    {p : Word n × GapVec m n // wordAvoids S p.1 ∧ dcount p.1 + gapSum p.2=m} where
  toFun h := by
    let d := foldWord h.val
    have H := (good_word_iff S d (fold_sorted h.val)).mp (by simpa [d] using h.property)
    have hc := (sorted_positive_iff_gap d).mp ⟨fold_sorted h.val,H.2⟩
    exact ⟨(d.1,makeGaps d),H.1,makeGaps_mass d hc⟩
  invFun p := by
    let d : Decorated m n := (p.val.1,unpackGaps p.val.1 p.val.2 p.property.2)
    have hs := (sorted_positive_iff_gap d).mpr (unpack_gapCond _ _ p.property.2)
    exact ⟨unfoldWord d,(good_word_iff S d hs.1).mpr ⟨p.property.1,hs.2⟩⟩
  left_inv h := by
    apply Subtype.ext
    let d := foldWord h.val
    have H := (good_word_iff S d (fold_sorted h.val)).mp (by simpa [d] using h.property)
    have hc := (sorted_positive_iff_gap d).mp ⟨fold_sorted h.val,H.2⟩
    change unfoldWord (d.1,unpackGaps d.1 (makeGaps d) _) = h.val
    rw [unpack_makeGaps d hc]
    simpa [d]
  right_inv p := by
    apply Subtype.ext
    let d : Decorated m n := (p.val.1,unpackGaps p.val.1 p.val.2 p.property.2)
    have hs := (sorted_positive_iff_gap d).mpr (unpack_gapCond _ _ p.property.2)
    change ((foldWord (unfoldWord d)).1,makeGaps (foldWord (unfoldWord d))) = p.val
    rw [fold_unfold d hs.1]
    have h := makeGaps_unpack p.val.1 p.val.2 p.property.2
    exact Prod.ext rfl h

theorem admissibleHist_weight (S : Finset Pattern) (m n : ℕ)
    (h : {h : History m n // good S (List.ofFn h)}) :
    historyWeight h.val =
    major ((admissibleHistEquiv S m n h).val.1) +
      gapWeight ((admissibleHistEquiv S m n h).val.2) := by
  let d := foldWord h.val
  have H := (good_word_iff S d (fold_sorted h.val)).mp (by simpa [d] using h.property)
  have hc := (sorted_positive_iff_gap d).mp ⟨fold_sorted h.val,H.2⟩
  change historyWeight h.val = major d.1 + gapWeight (makeGaps d)
  rw [← unfold_fold h.val,weight_unfold]
  exact makeGaps_weight d hc

#print axioms gapEquiv
#print axioms admissibleHistEquiv
#print axioms admissibleHist_weight
end
end SignedExtrema
