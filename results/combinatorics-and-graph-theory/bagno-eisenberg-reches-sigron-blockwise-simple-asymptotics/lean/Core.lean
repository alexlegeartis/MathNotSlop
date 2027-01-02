import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.NatAntidiagonal
open Finset
namespace Blockwise
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
/-- The positions or values a,...,a+l-1, in zero-based notation. -/
def seg (n a l : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x => a ≤ x.val ∧ x.val < a+l
@[simp] lemma mem_seg {n a l : ℕ} {x : Fin n} :
    x ∈ seg n a l ↔ a ≤ x.val ∧ x.val < a+l := by simp [seg]
def At {n : ℕ} (p : Perm n) (a b l : ℕ) : Prop :=
  a+l≤n ∧ b+l≤n ∧ (seg n a l).image p = seg n b l
instance {n : ℕ} (p : Perm n) (a b l : ℕ) : Decidable (At p a b l) := by
  unfold At; infer_instance
def Simple {n : ℕ} (p : Perm n) : Prop :=
  ∀ a b l : Fin (n+1), 2≤l.val → l.val<n → ¬ At p a.val b.val l.val
instance {n : ℕ} (p : Perm n) : Decidable (Simple p) := by
  unfold Simple; infer_instance
/-- Order-separation of the two consecutive pieces of an interval, in
    either ascending (direct sum) or descending (skew sum) order. -/
def Split {n : ℕ} (p : Perm n) (a l t : ℕ) : Prop :=
  (∀ x y : Fin n, x∈seg n a t → y∈seg n (a+t) (l-t) → p x < p y) ∨
  (∀ x y : Fin n, x∈seg n a t → y∈seg n (a+t) (l-t) → p y < p x)
instance {n : ℕ} (p : Perm n) (a l t : ℕ) : Decidable (Split p a l t) := by
  unfold Split; infer_instance
/-- BERS Definition 3.1: no interval, including the whole permutation,
    admits a decomposition into two nonempty direct/skew-sum parts. -/
def BW {n : ℕ} (p : Perm n) : Prop :=
  ∀ a b l t : Fin (n+1), 0<t.val → t.val<l.val →
      At p a.val b.val l.val → ¬ Split p a.val l.val t.val
instance {n : ℕ} (p : Perm n) : Decidable (BW p) := by
  unfold BW; infer_instance
abbrev SimpPerm (n : ℕ) := {p : Perm n // Simple p}
abbrev BWPerm (n : ℕ) := {p : Perm n // BW p}
def sc (n : ℕ) : ℕ := Fintype.card (SimpPerm n)
def wc (n : ℕ) : ℕ := Fintype.card (BWPerm n)
abbrev BadPerm (n : ℕ) := {p : Perm n // BW p ∧ ¬ Simple p}
def rc (n : ℕ) : ℕ := Fintype.card (BadPerm n)
lemma sc_le (n : ℕ) : sc n ≤ n.factorial := by
  simpa [sc,Fintype.card_perm] using (Fintype.card_le_of_injective Subtype.val
      (Subtype.val_injective : Function.Injective (Subtype.val : SimpPerm n → Perm n)))
lemma wc_le (n : ℕ) : wc n ≤ n.factorial := by
  simpa [wc,Fintype.card_perm] using (Fintype.card_le_of_injective Subtype.val
      (Subtype.val_injective : Function.Injective (Subtype.val : BWPerm n → Perm n)))
lemma rc_le (n : ℕ) : rc n ≤ n.factorial := by
  simpa [rc,Fintype.card_perm] using (Fintype.card_le_of_injective Subtype.val
      (Subtype.val_injective : Function.Injective (Subtype.val : BadPerm n → Perm n)))
lemma at_not_simple {n : ℕ} {p : Perm n} {a b l : ℕ} (h : At p a b l)
    (hl : 2≤l) (hn : l<n) : ¬Simple p := by
  intro hs
  have ha : a<n+1 := by have := h.1; omega
  have hb : b<n+1 := by have := h.2.1; omega
  exact hs ⟨a,ha⟩ ⟨b,hb⟩ ⟨l,by omega⟩ hl hn h
lemma bw_one (p : Perm 1) : BW p := by
  intro a b l t h1 h2 h _
  have := h.1
  omega
def bw_one_unique : Unique (BWPerm 1) where
  default := ⟨Equiv.refl _, bw_one _⟩
  uniq p := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact Subsingleton.elim _ _
lemma wc_one : wc 1=1 := by
  letI := bw_one_unique
  exact Fintype.card_unique
/-- Nonnegative excess lengths. Each top-level size is one or at least four. -/
structure Shape (n : ℕ) where
  k : ℕ
  hk : 4≤k
  len : Fin k → ℕ
  allowed : ∀ i, len i = 1 ∨ 4≤len i
  total : ∑ i,len i=n
abbrev Shape.Data {n : ℕ} (s : Shape n) :=
  SimpPerm s.k × ((i : Fin s.k) → BWPerm (s.len i))
abbrev Root (n : ℕ) := (s : Shape n) × s.Data
def Shape.posStart {n : ℕ} (s : Shape n) (i : Fin s.k) :=
  ∑ j : Fin s.k, if j.val<i.val then s.len j else 0
def Shape.valStart {n : ℕ} (s : Shape n) (p : Perm s.k) (i : Fin s.k) :=
  ∑ j : Fin s.k, if (p j).val<(p i).val then s.len j else 0
lemma Shape.pos {n : ℕ} (s : Shape n) (i : Fin s.k) : 0<s.len i := by
  rcases s.allowed i with h|h <;> omega
lemma Shape.length_bound {n : ℕ} (s : Shape n) (i : Fin s.k) : s.len i≤n-3 := by
  classical
  have h : s.k-1 ≤ ∑ j ∈ (Finset.univ.erase i),s.len j := by
    calc
      s.k-1 = ∑ _j ∈ (Finset.univ.erase i : Finset (Fin s.k)),(1:ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun j _=>s.pos j)
  have he := Finset.sum_erase_add (s:=Finset.univ) s.len (Finset.mem_univ i)
  rw [s.total] at he
  have hk := s.hk
  omega
/-- The actual ordered inflation specification: every child forms an
    interval, and its values have the prescribed relative order. -/
def Inflates {n : ℕ} (r : Root n) (p : Perm n) : Prop :=
  (∀ i, At p (r.1.posStart i) (r.1.valStart r.2.1.val i) (r.1.len i)) ∧
  ∀ (i : Fin r.1.k) (x : Fin (r.1.len i)) (u : Fin n),
    u.val = r.1.posStart i + x.val →
    (p u).val = r.1.valStart r.2.1.val i + ((r.2.2 i).val x).val
/-- Precisely the unique simple root factorization for BERS blockwise
    permutations of size >=4 (Def.1.1, Thms2.9,3.2 and Rem.3.7).
    No asymptotic or root-type count is part of this input. -/
structure RootInput where
  equiv : ∀ n : ℕ, 4≤n → Root n ≃ BWPerm n
  inflate : ∀ n hn r, Inflates r ((equiv n hn r).val)
lemma root_bad {n : ℕ} (I : RootInput) (hn : 4≤n) (r : Root n)
    (h : ∃ i, 1 < r.1.len i) : ¬ Simple ((I.equiv n hn r).val) := by
  obtain ⟨i,hi⟩ := h
  exact at_not_simple ((I.inflate n hn r).1 i) (by omega) (by have := r.1.length_bound i; omega)
end Blockwise
