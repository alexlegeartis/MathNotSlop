import Word

namespace SignedExtrema
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def hAt {m n : ℕ} (g : Fin n → Fin (m+1)) (i : ℕ) : ℕ :=
  if h : i < n then (g ⟨i,h⟩).val else 0

theorem hAt_le {m n : ℕ} (g : Fin n → Fin (m+1)) (i : ℕ) : hAt g i ≤ m := by
  unfold hAt
  split
  · exact Nat.le_of_lt_succ (g _).isLt
  · omega

def rankAt {n : ℕ} (w : Word n) (i : Fin n) : ℕ :=
  letterRank (w.1 i) (w.2 i)

/-- 0-based position i is source descent i+1; terminal descent iff barred. -/
def descent {n : ℕ} (w : Word n) (i : ℕ) : ℕ :=
  if hi : i < n then
    if hj : i+1 < n then
      if rankAt w ⟨i+1,hj⟩ < rankAt w ⟨i,hi⟩ then 1 else 0
    else if w.2 ⟨i,hi⟩ then 1 else 0
  else 0

def dcount {n : ℕ} (w : Word n) : ℕ := ∑ i ∈ Finset.range n, descent w i
def major {n : ℕ} (w : Word n) : ℕ := ∑ i ∈ Finset.range n, (i+1)*descent w i

theorem descent_le {n : ℕ} (w : Word n) (i : ℕ) : descent w i ≤ 1 := by
  unfold descent
  split
  · split <;> split <;> omega
  · omega

theorem dcount_le {n : ℕ} (w : Word n) : dcount w ≤ n := by
  unfold dcount
  calc
    _ ≤ ∑ _ ∈ Finset.range n, 1 := Finset.sum_le_sum fun i _ => descent_le w i
    _ = n := by simp

def gapCond {m n : ℕ} (d : Decorated m n) : Prop :=
  ∀ i < n, hAt d.2 (i+1) + descent d.1 i ≤ hAt d.2 i

theorem internal_gap_iff {m n : ℕ} (d : Decorated m n) (i : ℕ)
    (hi : i+1 < n) :
    hAt d.2 (i+1) + descent d.1 i ≤ hAt d.2 i ↔
      wordKey d ⟨i,by omega⟩ < wordKey d ⟨i+1,hi⟩ := by
  have hii : i < n := by omega
  let a : Fin n := ⟨i,hii⟩
  let b : Fin n := ⟨i+1,hi⟩
  have hne : rankAt d.1 a ≠ rankAt d.1 b := by
    intro h
    have he := rank_eq_label (d.1.1 a) (d.1.1 b) (d.1.2 a) (d.1.2 b) h
    have hef := d.1.1.injective he
    have := congrArg Fin.val hef
    simp [a,b] at this
  have ha : (d.2 a).val ≤ m := Nat.le_of_lt_succ (d.2 a).isLt
  have hb : (d.2 b).val ≤ m := Nat.le_of_lt_succ (d.2 b).isLt
  simp only [hAt,descent,dif_pos hii,dif_pos hi,wordKey,Prod.Lex.toLex_lt_toLex]
  change (d.2 b).val + (if rankAt d.1 b < rankAt d.1 a then 1 else 0) ≤ (d.2 a).val ↔
    m-(d.2 a).val < m-(d.2 b).val ∨
      m-(d.2 a).val = m-(d.2 b).val ∧ rankAt d.1 a < rankAt d.1 b
  split <;> omega

theorem terminal_gap_iff {m n : ℕ} (d : Decorated m n) (i : ℕ)
    (hi : i < n) (hj : ¬ i+1 < n) :
    hAt d.2 (i+1) + descent d.1 i ≤ hAt d.2 i ↔
      d.1.2 ⟨i,hi⟩ = true → 0 < (d.2 ⟨i,hi⟩).val := by
  rw [hAt,dif_neg hj,hAt,dif_pos hi,descent,dif_pos hi,dif_neg hj,zero_add]
  change ((if d.1.2 ⟨i,hi⟩ = true then 1 else 0) : ℕ) ≤ (d.2 ⟨i,hi⟩).val ↔ _
  by_cases h : d.1.2 ⟨i,hi⟩ = true
  · simp only [h,if_true,true_implies]
    omega
  · simp [h]

theorem sorted_positive_iff_gap {m n : ℕ} (d : Decorated m n) :
    sorted d ∧ allPositive d ↔ gapCond d := by
  constructor
  · rintro ⟨hs,hp⟩ i hi
    by_cases hj : i+1 < n
    · exact (internal_gap_iff d i hj).mpr (hs (show (⟨i,hi⟩ : Fin n) < ⟨i+1,hj⟩ from Nat.lt_succ_self i))
    · exact (terminal_gap_iff d i hi hj).mpr (hp ⟨i,hi⟩)
  · intro Hg
    have hs : sorted d := by
      unfold sorted
      cases n with
      | zero => intro i; exact Fin.elim0 i
      | succ n =>
        rw [Fin.strictMono_iff_lt_succ]
        intro i
        have hj : i.val+1 < n+1 := by omega
        exact (internal_gap_iff d i.val hj).mp (Hg i.val (by omega))
    refine ⟨hs,?_⟩
    intro i hi
    by_contra hzero
    have hz : (d.2 i).val = 0 := by omega
    have hin := i.isLt
    let j : Fin n := ⟨n-1,by omega⟩
    have hterm := (terminal_gap_iff d j.val j.isLt (by simp [j]; omega)).mp (Hg j.val j.isLt)
    have hi_le : i ≤ j := by change i.val ≤ n-1; omega
    have hterm' : d.1.2 j = true → 0 < (d.2 j).val := hterm
    obtain he|hlt := eq_or_lt_of_le hi_le
    · have hsign : d.1.2 j = true := by rw [←he]; exact hi
      have hpos := hterm' hsign
      rw [←he] at hpos
      exact hzero hpos
    · have hk := hs hlt
      simp only [wordKey,Prod.Lex.toLex_lt_toLex,hz,Nat.sub_zero] at hk
      have hval := (d.2 j).isLt
      have h0 : (d.2 j).val = 0 := by omega
      have hr : rankAt d.1 i < rankAt d.1 j := by
        change letterRank (d.1.1 i) (d.1.2 i) < letterRank (d.1.1 j) (d.1.2 j)
        omega
      have hj : d.1.2 j = true := by
        by_contra hfalse
        have hfj : d.1.2 j = false := Bool.eq_false_of_not_eq_true hfalse
        have hpi := (d.1.1 i).isLt
        have hpj := (d.1.1 j).isLt
        simp [rankAt,letterRank,hi,hfj] at hr
        omega
      exact (Nat.ne_of_gt (hterm' hj)) h0

/-- Suffix sums over the indexed positions. -/
def suffix (n : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  ∑ j ∈ Finset.range n, if i ≤ j then f j else 0

theorem suffix_zero (n : ℕ) (f : ℕ → ℕ) : suffix n f 0 = ∑ j ∈ Finset.range n, f j := by
  simp [suffix]

theorem suffix_end (n : ℕ) (f : ℕ → ℕ) {i : ℕ} (hi : n ≤ i) : suffix n f i = 0 := by
  unfold suffix
  apply Finset.sum_eq_zero
  intro j hj
  rw [if_neg (by have h := Finset.mem_range.mp hj; omega)]

theorem suffix_step (n : ℕ) (f : ℕ → ℕ) {i : ℕ} (hi : i < n) :
    suffix n f i = f i + suffix n f (i+1) := by
  unfold suffix
  calc
    _ = ∑ j ∈ Finset.range n, ((if j=i then f i else 0) + (if i+1≤j then f j else 0)) := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : j=i
      · subst j
        simp
      · by_cases hh : i ≤ j
        · simp [h,hh,show i+1≤j by omega]
        · simp [h,hh,show ¬ i+1≤j by omega]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp [Finset.mem_range.mpr hi]

theorem suffix_le_total (n : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    suffix n f i ≤ ∑ j ∈ Finset.range n, f j := by
  unfold suffix
  apply Finset.sum_le_sum
  intro j hj
  split <;> omega

theorem sum_suffix (n : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range n, suffix n f i) =
      ∑ j ∈ Finset.range n, (j+1)*f j := by
  unfold suffix
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn := Finset.mem_range.mp hj
  have hf : (Finset.range n).filter (fun i => i≤j) = Finset.range (j+1) := by
    ext i
    simp
    omega
  rw [← Finset.sum_filter, hf]
  simp [Nat.mul_comm]

theorem sum_fin_hAt {m n : ℕ} (g : Fin n → Fin (m+1)) :
    (∑ i : Fin n, (g i).val) = ∑ i ∈ Finset.range n, hAt g i := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  simp [hAt,i.isLt]

#print axioms sorted_positive_iff_gap
#print axioms sum_suffix
end
end SignedExtrema
