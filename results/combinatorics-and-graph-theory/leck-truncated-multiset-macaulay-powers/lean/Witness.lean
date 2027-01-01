import Next
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.BigOperators
open Finset
open scoped BigOperators
namespace Leck
noncomputable section
variable {m n k : ℕ}
local instance : (p : Prop) → Decidable p := Classical.propDecidable

/-- A row of support s: first s entries one, with e extra units in entry 0. -/
def row (s e : ℕ) (i : Fin n) : ℕ :=
  (if i.val<s then 1 else 0)+(if i.val=0 ∧ 0<s then e else 0)
lemma row_le {s e : ℕ} (he : e+1≤k) (i : Fin n) : row s e i≤k := by
  unfold row
  split_ifs <;> omega
lemma row_zero_iff (s e : ℕ) (i : Fin n) : row s e i=0 ↔ s≤i.val := by
  unfold row
  split_ifs <;> omega
lemma row_sum {s e : ℕ} (hs : s<n) (he : s=0→e=0) :
    ∑ i : Fin n,row s e i=s+e := by
  unfold row
  rw [sum_add_distrib]
  have h₁ : ∑ i : Fin n,(if i.val<s then 1 else 0)=s := by
    rw [← sum_filter,← card_eq_sum_ones,Fin.card_filter_val_lt,Nat.min_eq_right hs.le]
  have h₂ : ∑ i : Fin n,(if i.val=0 ∧ 0<s then e else 0)=e := by
    by_cases hz : 0<s
    · let i₀ : Fin n := ⟨0,by omega⟩
      rw [sum_eq_single i₀]
      · simp [i₀,hz]
      · intro i hi hine
        have hne : i.val≠0 := fun h => hine (Fin.ext h)
        simp [hne]
      · simp
    · have hzero : e=0 := he (by omega)
      simp [hzero]
  rw [h₁,h₂]

/-- Every support/excess profile in the proof is realized by an actual point,
with e=0 on an empty row. -/
def profile (s e : Fin m→ℕ) (hs : ∀ j,s j<n) (he : ∀ j,e j+1≤k)
    (hz : ∀ j,s j=0→e j=0) : Pt m n k :=
  mkPt (fun c => row (s c.1) (e c.1) c.2)
    (fun c => row_le (he c.1) c.2)
    (fun j => ⟨⟨s j,hs j⟩,(row_zero_iff _ _ _).mpr le_rfl⟩)
@[simp] lemma profile_val (s e : Fin m→ℕ) (hs : ∀ j,s j<n) (he : ∀ j,e j+1≤k)
    (hz : ∀ j,s j=0→e j=0) (c : Coord m n) :
    v (profile s e hs he hz) c=row (s c.1) (e c.1) c.2 := rfl
lemma profile_rank (s e : Fin m→ℕ) (hs : ∀ j,s j<n) (he : ∀ j,e j+1≤k)
    (hz : ∀ j,s j=0→e j=0) :
    rk (profile s e hs he hz)=∑ j,(s j+e j) := by
  rw [rk,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j hj
  simpa only [profile_val] using (row_sum (hs j) (hz j) : _)
lemma profile_support (s e : Fin m→ℕ) (hs : ∀ j,s j<n) (he : ∀ j,e j+1≤k)
    (hz : ∀ j,s j=0→e j=0) (j : Fin m) :
    support (profile s e hs he hz) j=s j := by
  unfold support
  calc
    _ = ∑ i : Fin n, (if i.val<s j then 1 else 0) := by
      apply sum_congr rfl
      intro i hi
      simp only [suppIndicator,profile_val,row_zero_iff]
      by_cases h : i.val<s j
      · simp [h,show ¬s j≤i.val by omega]
      · simp [h,show s j≤i.val by omega]
    _ = s j := by
      rw [← sum_filter,← card_eq_sum_ones,Fin.card_filter_val_lt,Nat.min_eq_right (hs j).le]

def oneProfile {m : ℕ} (j : Fin m) (r : ℕ) : Fin m→ℕ := fun b => if b=j then r else 0

def oneBlock (j : Fin m) (r e : ℕ) (hr : 0<r) (hn : r<n) (he : e+1≤k) : Pt m n k :=
  profile (oneProfile j r) (oneProfile j e)
    (by intro b; unfold oneProfile; split_ifs <;> omega)
    (by intro b; unfold oneProfile; split_ifs <;> omega)
    (by intro b; unfold oneProfile; split_ifs <;> omega)

lemma oneBlock_rank (j : Fin m) (r e : ℕ) (hr : 0<r) (hn : r<n) (he : e+1≤k) :
    rk (oneBlock j r e hr hn he)=r+e := by
  rw [oneBlock,profile_rank]
  unfold oneProfile
  rw [sum_eq_single j]
  · simp
  · intro b hb hne
    simp [hne]
  · simp
lemma oneBlock_support (j : Fin m) (r e : ℕ) (hr : 0<r) (hn : r<n) (he : e+1≤k)
    (b : Fin m) :
    support (oneBlock j r e hr hn he) b=if b=j then r else 0 := by
  rw [oneBlock,profile_support]
  rfl
lemma oneBlock_sat (j : Fin m) (r e : ℕ) (hr : 0<r) (hn : r<n) (he : e+1≤k) :
    v (oneBlock j r e hr hn he) (j,⟨0,by omega⟩)=e+1 := by
  simp [oneBlock,profile_val,oneProfile,row,hr,Nat.add_comm]
lemma oneBlock_sole (j : Fin m) (r e : ℕ) (hr : 0<r) (hn : r<n) (he : e+1≤k)
    (h : r=n-1) : sole (oneBlock j r e hr hn he) (j,⟨r,hn⟩) := by
  ext i
  change i∈zeros (oneBlock j r e hr hn he) j ↔ i∈{(⟨r,hn⟩ : Fin n)}
  rw [mem_zeros,mem_singleton]
  simp only [oneBlock,profile_val,oneProfile,if_true,row_zero_iff]
  constructor
  · intro hi
    apply Fin.ext
    change i.val=r
    have H := i.isLt
    omega
  · intro hi
    subst i
    exact le_rfl

lemma prod_single_exception {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι→ℕ) (a : ι) (N : ℕ)
    (h : ∀ b≠a,f b=N) : ∏ b,f b=f a*N^(Fintype.card ι-1) := by
  have H := prod_erase_mul univ f (mem_univ a)
  have he : ∏ b ∈ (univ : Finset ι).erase a, f b =
      ∏ b ∈ (univ : Finset ι).erase a, N := by
    apply prod_congr rfl
    intro b hb
    exact h b (mem_erase.mp hb).1
  rw [he,prod_const,card_erase_of_mem (mem_univ a),card_univ] at H
  exact H.symm.trans (mul_comm _ _)

lemma prod_two_exception {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι→ℕ)
    {a b : ι} (hab : a≠b) (N : ℕ) (h : ∀ j≠a, j≠b→f j=N) :
    ∏ j,f j=f a*f b*N^(Fintype.card ι-2) := by
  have H₁ := prod_erase_mul univ f (mem_univ a)
  have H₂ := prod_erase_mul ((univ : Finset ι).erase a) f (mem_erase.mpr ⟨hab.symm,mem_univ b⟩)
  have he : ∏ j ∈ ((univ : Finset ι).erase a).erase b, f j =
      ∏ j ∈ ((univ : Finset ι).erase a).erase b, N := by
    apply prod_congr rfl
    intro j hj
    exact h j (mem_erase.mp (mem_erase.mp hj).2).1 (mem_erase.mp hj).1
  rw [he,prod_const,card_erase_of_mem (mem_erase.mpr ⟨hab.symm,mem_univ b⟩),
    card_erase_of_mem (mem_univ a),card_univ,Nat.sub_sub] at H₂
  rw [← H₁,← H₂]
  ac_rfl

lemma oneBlock_top (j : Fin m) (r e : ℕ) (hr : 0<r) (hn : r<n) (he : e+1≤k) :
    (upper rk leP (topRank m n k) (oneBlock j r e hr hn he)).card=(n-r)*n^(m-1) := by
  rw [top_shadow_card _ (by omega)]
  have H := prod_single_exception (fun b => n-support (oneBlock j r e hr hn he) b) j n
    (by intro b hb; simp [oneBlock_support,hb])
  simpa [oneBlock_support] using H

def twoProfile (a b : Fin m) (r s : ℕ) : Fin m→ℕ :=
  fun j => if j=a then r else if j=b then s else 0

def twoBlock (a b : Fin m) (r s : ℕ) (hr : r<n) (hs : s<n) (hk : 0<k) : Pt m n k :=
  profile (twoProfile a b r s) (fun _=>0)
    (by intro j; unfold twoProfile; split_ifs <;> omega)
    (by intro j; omega) (by intro j hj; rfl)

lemma twoBlock_rank (a b : Fin m) (hab : a≠b) (r s : ℕ) (hr : r<n) (hs : s<n) (hk : 0<k) :
    rk (twoBlock a b r s hr hs hk)=r+s := by
  rw [twoBlock,profile_rank]
  simp only [add_zero]
  have H : ∑ j : Fin m,twoProfile a b r s j =
      ∑ j : Fin m, ((if j=a then r else 0)+(if j=b then s else 0)) := by
    apply sum_congr rfl
    intro j hj
    by_cases ha : j=a
    · subst j; simp [twoProfile,hab]
    · simp [twoProfile,ha]
  rw [H,sum_add_distrib]
  simp
lemma twoBlock_support (a b : Fin m) (r s : ℕ) (hr : r<n) (hs : s<n) (hk : 0<k) (j : Fin m) :
    support (twoBlock a b r s hr hs hk) j=twoProfile a b r s j := by
  rw [twoBlock,profile_support]

lemma twoBlock_top (a b : Fin m) (hab : a≠b) (r s : ℕ) (hr : r<n) (hs : s<n) (hk : 0<k) :
    (upper rk leP (topRank m n k) (twoBlock a b r s hr hs hk)).card=
      (n-r)*(n-s)*n^(m-2) := by
  rw [top_shadow_card _ hk]
  have H := prod_two_exception (fun j => n-support (twoBlock a b r s hr hs hk) j) hab n
    (by intro j hja hjb; simp [twoBlock_support,twoProfile,hja,hjb])
  simpa [twoBlock_support,twoProfile,hab.symm] using H

#print axioms profile_rank
#print axioms profile_support
#print axioms oneBlock_top
#print axioms oneBlock_sat
#print axioms oneBlock_sole
#print axioms twoBlock_top
end
end Leck
