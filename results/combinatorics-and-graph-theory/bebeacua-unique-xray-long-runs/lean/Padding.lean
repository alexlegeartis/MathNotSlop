import Conjecture

open Finset
namespace Bebeacua

def topRow (n : ℕ) : Row (n+1) :=
  mkRow (n+1) (n+1) (by omega) (by omega)

def liftRow {n : ℕ} (r : Row n) : Row (n+1) :=
  mkRow (n+1) r.val (row_bounds r).1 (by have h := (row_bounds r).2; omega)

def lowerRow {n : ℕ} (r : Row (n+1)) (h : r.val≤n) : Row n :=
  mkRow n r.val (row_bounds r).1 h

@[simp] theorem liftRow_val {n : ℕ} (r : Row n) : (liftRow r).val=r.val := rfl
@[simp] theorem topRow_val (n : ℕ) : (topRow n).val=n+1 := rfl
@[simp] theorem lowerRow_val {n : ℕ} (r : Row (n+1)) (h : r.val≤n) :
    (lowerRow r h).val=r.val := rfl

theorem liftRow_injective {n : ℕ} : Function.Injective (liftRow : Row n→Row (n+1)) :=
  fun x y h => Subtype.ext (congrArg (fun r : Row (n+1) => r.val) h)

@[simp] theorem lower_lift {n : ℕ} (r : Row n) (h : (liftRow r).val≤n) :
    lowerRow (liftRow r) h=r := Subtype.ext rfl

@[simp] theorem lift_lower {n : ℕ} (r : Row (n+1)) (h : r.val≤n) :
    liftRow (lowerRow r h)=r := Subtype.ext rfl

theorem lift_ne_top {n : ℕ} (r : Row n) : liftRow r≠topRow n := by
  intro h
  have he := congrArg (fun x : Row (n+1) => x.val) h
  have hb := (row_bounds r).2
  simp at he
  omega

theorem row_succ_cases {n : ℕ} (r : Row (n+1)) :
    (∃ x : Row n, r=liftRow x) ∨ r=topRow n := by
  by_cases h : r.val≤n
  · exact Or.inl ⟨lowerRow r h,(lift_lower r h).symm⟩
  · right
    apply Subtype.ext
    have hr := (row_bounds r).2
    change r.val=n+1
    omega

def padMap {n : ℕ} (p : Perm n) (r : Row (n+1)) : Row (n+1) :=
  if h : r.val≤n then liftRow (p (lowerRow r h)) else r

@[simp] theorem padMap_lift {n : ℕ} (p : Perm n) (r : Row n) :
    padMap p (liftRow r)=liftRow (p r) := by
  unfold padMap
  have h : (liftRow r).val≤n := (row_bounds r).2
  rw [dif_pos h,lower_lift]

@[simp] theorem padMap_top {n : ℕ} (p : Perm n) :
    padMap p (topRow n)=topRow n := by
  unfold padMap
  rw [dif_neg (by simp)]

theorem padMap_inverse {n : ℕ} (p : Perm n) :
    Function.LeftInverse (padMap p.symm) (padMap p) := by
  intro r
  rcases row_succ_cases r with ⟨x,rfl⟩|rfl <;> simp

/-- Adjoin a new largest fixed point to a genuine permutation. -/
def pad {n : ℕ} (p : Perm n) : Perm (n+1) where
  toFun := padMap p
  invFun := padMap p.symm
  left_inv := padMap_inverse p
  right_inv := padMap_inverse p.symm

@[simp] theorem pad_lift {n : ℕ} (p : Perm n) (r : Row n) :
    pad p (liftRow r)=liftRow (p r) := padMap_lift p r

@[simp] theorem pad_top {n : ℕ} (p : Perm n) :
    pad p (topRow n)=topRow n := padMap_top p

theorem pad_antiSum_lift {n : ℕ} (p : Perm n) (r : Row n) :
    antiSum (pad p) (liftRow r)=antiSum p r := by
  simp [antiSum]

@[simp] theorem pad_antiSum_top {n : ℕ} (p : Perm n) :
    antiSum (pad p) (topRow n)=2*(n+1) := by
  simp [antiSum]; omega

/-- Exact new histogram: old entries unchanged and a single new
highest antidiagonal contribution. -/
theorem pad_hist {n : ℕ} (p : Perm n) (s : ℕ) :
    hist (pad p) s=hist p s+(if s=2*(n+1) then 1 else 0) := by
  let old : Finset (Row (n+1)) := (sumRows p s).image liftRow
  let fresh : Finset (Row (n+1)) := if s=2*(n+1) then {topRow n} else ∅
  have hOld (r : Row n) : liftRow r∈old ↔ r∈sumRows p s := by
    simp only [old,Finset.mem_image]
    exact ⟨fun ⟨x,hx,he⟩ => (liftRow_injective he) ▸ hx,fun hr => ⟨r,hr,rfl⟩⟩
  have hTop : topRow n∉old := by
    simp only [old,Finset.mem_image,not_exists]
    intro r hr
    exact lift_ne_top r hr.2
  have hfOld (r : Row n) : liftRow r∉fresh := by
    unfold fresh
    split_ifs
    · simpa only [Finset.mem_singleton] using lift_ne_top r
    · exact Finset.notMem_empty _
  have hfTop : topRow n∈fresh ↔ s=2*(n+1) := by
    unfold fresh; split_ifs <;> simp_all
  have hUnion : sumRows (pad p) s=old∪fresh := by
    ext r
    rcases row_succ_cases r with ⟨x,rfl⟩|rfl
    · simp [Finset.mem_union,mem_sumRows,pad_antiSum_lift,hOld,hfOld]
    · simp [Finset.mem_union,mem_sumRows,pad_antiSum_top,hTop,hfTop,eq_comm]
  have hDisj : Disjoint old fresh := by
    apply Finset.disjoint_left.mpr
    intro r hr hf
    rcases row_succ_cases r with ⟨x,rfl⟩|rfl
    · exact hfOld x hf
    · exact hTop hr
  have hOldCard : old.card=hist p s :=
    Finset.card_image_of_injective _ liftRow_injective
  have hFreshCard : fresh.card=(if s=2*(n+1) then 1 else 0) := by
    unfold fresh; split_ifs <;> simp
  change (sumRows (pad p) s).card=_
  rw [hUnion,Finset.card_union_of_disjoint hDisj,hOldCard,hFreshCard]

/-- At the highest possible sum for an (n+1)-permutation, the cell
with row and column n+1 is the only possible entry. -/
theorem highest_pos_forces_top {n : ℕ} (q : Perm (n+1))
    (h : 0<hist q (2*(n+1))) : q (topRow n)=topRow n := by
  obtain ⟨r,hr⟩ := Finset.card_pos.mp h
  have hs := mem_sumRows.mp hr
  have h1 := (row_bounds r).2
  have h2 := (row_bounds (q r)).2
  unfold antiSum at hs
  have he : r=topRow n := Subtype.ext (by change r.val=n+1; omega)
  have he' : q r=topRow n := Subtype.ext (by change (q r).val=n+1; omega)
  rwa [he] at he'

theorem top_fix_symm {n : ℕ} {q : Perm (n+1)} (h : q (topRow n)=topRow n) :
    q.symm (topRow n)=topRow n := by
  apply q.injective
  simp [h]

theorem q_old_bound {n : ℕ} {q : Perm (n+1)} (hfix : q (topRow n)=topRow n)
    (r : Row n) : (q (liftRow r)).val≤n := by
  have hb := (row_bounds (q (liftRow r))).2
  by_contra! hgt
  have he : q (liftRow r)=topRow n :=
    Subtype.ext (by change (q (liftRow r)).val=n+1; omega)
  have he' := q.injective (he.trans hfix.symm)
  exact lift_ne_top r he'

def unpadMap {n : ℕ} (q : Perm (n+1)) (hfix : q (topRow n)=topRow n)
    (r : Row n) : Row n :=
  lowerRow (q (liftRow r)) (q_old_bound hfix r)

@[simp] theorem lift_unpadMap {n : ℕ} (q : Perm (n+1))
    (hfix : q (topRow n)=topRow n) (r : Row n) :
    liftRow (unpadMap q hfix r)=q (liftRow r) := by simp [unpadMap]

theorem unpadMap_inverse {n : ℕ} (q : Perm (n+1))
    (hfix : q (topRow n)=topRow n) :
    Function.LeftInverse (unpadMap q.symm (top_fix_symm hfix)) (unpadMap q hfix) := by
  intro r
  apply liftRow_injective
  simp

/-- Restrict a permutation known to fix the new largest index. -/
def unpad {n : ℕ} (q : Perm (n+1)) (hfix : q (topRow n)=topRow n) : Perm n where
  toFun := unpadMap q hfix
  invFun := unpadMap q.symm (top_fix_symm hfix)
  left_inv := unpadMap_inverse q hfix
  right_inv := unpadMap_inverse q.symm (top_fix_symm hfix)

@[simp] theorem lift_unpad {n : ℕ} (q : Perm (n+1))
    (hfix : q (topRow n)=topRow n) (r : Row n) :
    liftRow (unpad q hfix r)=q (liftRow r) := lift_unpadMap q hfix r

theorem pad_unpad {n : ℕ} (q : Perm (n+1)) (hfix : q (topRow n)=topRow n) :
    pad (unpad q hfix)=q := by
  apply Equiv.ext
  intro r
  rcases row_succ_cases r with ⟨x,rfl⟩|rfl <;> simp [hfix]

/-- Unique reconstruction is preserved by adding the largest fixed
point; no assumption on reconstructions other than being permutations. -/
theorem pad_preserves_unique {n : ℕ} {p : Perm n} (hp : UniqueXray p) :
    UniqueXray (pad p) := by
  intro q hq
  have h := (xray_eq_iff_hist q (pad p)).mp hq
  have ht : 0<hist q (2*(n+1)) := by
    rw [h,pad_hist]
    simp
  have hfix := highest_pos_forces_top q ht
  let r := unpad q hfix
  have he : pad r=q := pad_unpad q hfix
  have hs : ∀ s, hist r s=hist p s := by
    intro s
    have hhs := h s
    rw [← he,pad_hist,pad_hist] at hhs
    exact Nat.add_right_cancel hhs
  have hrp := hp r ((xray_eq_iff_hist r p).mpr hs)
  rw [← he,hrp]

theorem pad_preserves_run {n start len : ℕ} {p : Perm n}
    (hp : PositiveRun p start len) : PositiveRun (pad p) start len := by
  obtain ⟨hb,hr⟩ := hp
  refine ⟨by omega,?_⟩
  intro j hj
  change 0<hist (pad p) (start+j+2)
  rw [pad_hist]
  have h := hr j hj
  change 0<hist p (start+j+2) at h
  omega

/-- Repeated padding extends a unique run to every larger order. -/
theorem extend_unique_run {n start len : ℕ} (p : Perm n)
    (hu : UniqueXray p) (hr : PositiveRun p start len) :
    ∀ m≥n, ∃ q : Perm m, UniqueXray q ∧ PositiveRun q start len := by
  intro m hm
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => exact ⟨p,hu,hr⟩
  | succ d ih =>
    obtain ⟨q,hq,hqr⟩ := ih (by omega)
    exact ⟨pad q,pad_preserves_unique hq,pad_preserves_run hqr⟩

/-- Exact concluding bound in the note: for every n≥5, a uniquely
reconstructible x-ray has a run of at least floor((n−1)/4)+1.
The maximum is not determined. -/
theorem all_orders_run_lower_bound (n : ℕ) (hn : 5≤n) :
    ∃ (p : Perm n) (start : ℕ), degeneracy p=1 ∧
      PositiveRun p start ((n-1)/4+1) := by
  let k := (n-1)/4
  have hk : order k≤n := by unfold order k; omega
  obtain ⟨p,hp,hr⟩ := extend_unique_run (family k) (family_uniqueXray k)
    (family_positive_run k) n hk
  exact ⟨p,5*k,(degeneracy_one_iff _).mpr hp,hr⟩

#print axioms pad_hist
#print axioms pad_preserves_unique
#print axioms pad_preserves_run
#print axioms all_orders_run_lower_bound
end Bebeacua
