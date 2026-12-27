import Jordan.Step
import Jordan.Tail
import Mathlib.Data.Fintype.Basic

namespace Jordan.Boxes
open Finset
open scoped Classical
noncomputable section
variable {I P X : Type} [Fintype I] [Fintype P] (B : Boxes I P X)

def front (m : ℕ) := univ.filter fun p => B.n p ≤ m
def layer (m : ℕ) := univ.filter fun p => B.n p = m

def Counts : Prop :=
  ∀ m, 0 < m → (B.layer m).card ≤ if m ≤ 9240 then slots m else rough m

omit [Fintype I] in
lemma front_zero : B.front 0 = ∅ := by
  ext p
  simp [front, (B.pos p).ne']

omit [Fintype I] in
lemma front_succ (m : ℕ) : B.front (m+1) = B.front m ∪ B.layer (m+1) := by
  ext p
  simp only [front, layer, mem_union, mem_filter, mem_univ, true_and]
  omega

omit [Fintype P] in
/-- Spend all slots for one norm. A missing prime just enlarges the bounds.
The invariant H may depend on the number already spent in this layer. -/
lemma spend {s : Finset P} {v : Law ℕ} {c : ℚ} (h : B.Safe s v c)
    {m : ℕ} (hm : 0 < m) (H : ℕ → Law ℕ → ℚ → Prop) (h0 : H 0 v c)
    (r : ℕ) (hs : ∀ i, i < r → ∀ l a, H i l a → ∀ L, 45 ≤ L →
      H (i+1) (advance hm L l) (a + charge m l))
    (t : Finset P) (ht : t.card ≤ r) (hf : ∀ p ∈ t, p ∉ s ∧ B.n p = m) :
    ∃ l a, B.Safe (s ∪ t) l a ∧ H r l a := by
  induction r generalizing t with
  | zero =>
    have : t = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)
    exact ⟨v,c,by simpa [this],h0⟩
  | succ r ih =>
    have prev := ih (fun i hi => hs i (by omega))
    rcases t.eq_empty_or_nonempty with rfl | ht'
    · obtain ⟨l,a,h1,h2⟩ := prev ∅ (by simp) (by simp)
      exact ⟨_,_,h1.skip hm 45,hs r (by omega) l a h2 45 le_rfl⟩
    obtain ⟨p,hp⟩ := ht'
    obtain ⟨l,a,h1,h2⟩ := prev (t.erase p) (by rw [card_erase_of_mem hp]; omega)
      (fun i hi => hf i (mem_of_mem_erase hi))
    obtain ⟨hps,rfl⟩ := hf p hp
    let L := 45 + univ.sup (fun i => B.e i p)
    have hL (i) : B.e i p ≤ L :=
      le_trans (le_sup (f := fun i => B.e i p) (mem_univ i)) (Nat.le_add_left _ _)
    have he : s ∪ t = insert p (s ∪ t.erase p) := by rw [← union_insert, insert_erase hp]
    rw [he]
    exact ⟨_,_, h1.step (by simp [hps]) hL, hs r (by omega) l a h2 L (Nat.le_add_right _ _)⟩

lemma sweep {m : ℕ} {v : Law ℕ} {c : ℚ} (h : B.Safe (B.front m) v c)
    (r : ℕ) (hr : (B.layer (m+1)).card ≤ r)
    (H : ℕ → Law ℕ → ℚ → Prop) (h0 : H 0 v c)
    (hs : ∀ i, i < r → ∀ l a, H i l a → ∀ L, 45 ≤ L →
      H (i+1) (advance (Nat.succ_pos m) L l) (a + charge (m+1) l)) :
    ∃ l a, B.Safe (B.front (m+1)) l a ∧ H r l a := by
  rw [front_succ]
  refine B.spend h (Nat.succ_pos m) H h0 r hs _ hr ?_
  intro p hp
  have he := (mem_filter.mp hp).2
  exact ⟨by simp [front,he],he⟩

omit [Fintype I] [Fintype P] in
private lemma forget {v : Law ℕ} {c : ℚ} {x : State} (h : Precise v c x) :
    Coarse v c (x.p,x.s) := ⟨h.p,h.s⟩

variable {B} [Nonempty X] (hc : B.Counts)
include hc

lemma first (n : ℕ) (hn : n ≤ 45) :
    ∃ v c, B.Safe (B.front n) v c ∧ Precise v c (start n) := by
  induction n with
  | zero =>
    rw [front_zero]
    exact ⟨_,_,B.init,initial⟩
  | succ n ih =>
    obtain ⟨v,c,h,h'⟩ := ih (by omega)
    have hsize := hc (n+1) (by omega)
    rw [if_pos (by omega : n+1 ≤ 9240)] at hsize
    rw [start]
    refine B.sweep h _ hsize (fun i l a => Precise l a (rounds (early (n+1)) i (start n)))
      h' ?_
    intro i _ l a ha L hL
    rw [rounds]
    exact ha.next _ hn hL

lemma middle (k : ℕ) (hk : k ≤ 9195) :
    ∃ v c, B.Safe (B.front (k+45)) v c ∧ Coarse v c (stage k) := by
  induction k with
  | zero =>
    obtain ⟨v,c,h,h'⟩ := first hc 45 le_rfl
    refine ⟨v,c,h,?_⟩
    rw [← first_certificate]
    exact forget h'
  | succ k ih =>
    obtain ⟨v,c,h,h'⟩ := ih (by omega)
    have hsize := hc (k+46) (by omega)
    rw [if_pos (by omega : k+46 ≤ 9240)] at hsize
    rw [stage, show k+1+45 = k+45+1 by omega]
    refine B.sweep h _ hsize (fun i l a => Coarse l a (rounds (late (k+46)) i (stage k)))
      h' ?_
    intro i _ l a ha L _
    rw [rounds]
    exact ha.next _ L

lemma beyond (k : ℕ) :
    ∃ v c, B.Safe (B.front (9240+k)) v c ∧ c + reserve (count k) v < 973/1000 := by
  induction k with
  | zero =>
    obtain ⟨v,c,h,h'⟩ := middle hc 9195 le_rfl
    exact ⟨v,c,h,coarse_end h'⟩
  | succ k ih =>
    obtain ⟨v,c,h,h'⟩ := ih
    have hsize := hc (9240+k+1) (by omega)
    rw [if_neg (by omega : ¬9240+k+1 ≤ 9240)] at hsize
    rw [count_step, ← Nat.add_assoc]
    refine B.sweep h _ hsize (fun i l a => a + reserve (count k+i) l < 973/1000) h' ?_
    intro i hi l a ha L _
    rw [← Nat.add_assoc, add_assoc a]
    have hh := charge_reserve k i hi l L (Nat.succ_pos _)
    exact (add_le_add (le_refl a) hh).trans_lt ha

/-- No bound on the maximum norm or the prime powers of the moduli. -/
theorem uncovered : ∃ y : P → X, ∀ i, ¬∀ p, B.test i p (y p) := by
  obtain ⟨v,c,h,h'⟩ := beyond hc (univ.sup B.n)
  have hf : B.front (9240 + univ.sup B.n) = univ := by
    ext p
    exact mem_filter.trans (and_iff_left
      ((le_sup (f := B.n) (mem_univ p)).trans (Nat.le_add_left _ _)))
  rw [hf] at h
  exact finish h (((le_add_of_nonneg_right (reserve_nn _ _)).trans_lt h').trans (by norm_num))

end
end Jordan.Boxes
