import Wythoff.Digits
import Wythoff.Data

namespace Wythoff

def atQ (w k : Nat) := (w >>> (8*k)) % 256
def parent (w k : Nat) := (w >>> (88 + 4*k)) % 16
def dest (w b : Nat) := (w >>> (136 + 10*b)) % 1024

/-- Distance to the k-th child block. -/
def span (w : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => span w k + width (atQ w k)

def extendsAt (w b t : Nat) : Bool :=
  let k := parent w (b+t)
  let c := b+t - span w k
  k < 11 && span w k ≤ b+t && c < width (atQ w k) &&
    atQ (block (dest w b)) t == go (atQ w k) c

def closed (w : Nat) : Bool :=
  every (fun b => dest w b < totalBlocks && every (extendsAt w b) 11) (width (atQ w 0))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem allClosed : every (fun i => closed (block i)) totalBlocks = true := by decide +kernel

noncomputable section

/-- A witness for eleven successive states starting at the ordinary integer n. -/
def Fits (n w : Nat) : Prop := ∀ t, t < 11 → atQ w t = Q (n+t)

theorem Fits.shift {n w : Nat} (h : Fits n w) {t : Nat} (ht : t ≤ 11) :
    S (n+t) = S n + span w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← Nat.add_assoc, S_step, ih (by omega), ← h t (by omega), span, Nat.add_assoc]

theorem Fits.extend {n w b : Nat} (h : Fits n w) (hc : closed w = true) (hb : b < width (Q n)) :
    dest w b < totalBlocks ∧ Fits (S n+b) (block (dest w b)) := by
  have hh := checked hc (i := b) (by rw [h 0 (by decide)]; exact hb)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  refine ⟨hh.1, fun t ht => ?_⟩
  have e := checked hh.2 ht
  simp only [extendsAt, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at e
  obtain ⟨⟨⟨hk,he⟩,hw⟩,eq⟩ := e
  let k := parent w (b+t)
  change span w k ≤ b+t at he
  have hq := h k hk
  rw [hq] at hw eq
  have hr := (child (n+k) _ hw).2
  rw [h.shift (by omega)] at hr
  have : S n + span w k + (b+t - span w k) = S n + b + t := by omega
  rw [this] at hr
  exact eq.trans hr.symm

theorem rootFits : Fits 0 (block 0) := by
  have a : Q 0 = 164 := Q_zero
  have e := fun (m n q : Nat) (hs : S m = n) (hq : Q m = q) (b : Nat) (hb : b < width q) =>
    show S (n+b) = n+m+2*b ∧ Q (n+b) = go q b from by
      subst n q
      exact child m b hb
  have s1 := e 0 0 164 S_zero a 1 (by decide)
  have s2 := e 1 2 0 s1.1 s1.2 0 (by decide)
  have s3 := e 2 3 1 s2.1 s2.2 0 (by decide)
  have s4 := e 2 3 1 s2.1 s2.2 1 (by decide)
  have s5 := e 3 5 3 s3.1 s3.2 0 (by decide)
  have s6 := e 3 5 3 s3.1 s3.2 1 (by decide)
  have s7 := e 4 7 2 s4.1 s4.2 0 (by decide)
  have s8 := e 5 8 6 s5.1 s5.2 0 (by decide)
  have s9 := e 5 8 6 s5.1 s5.2 1 (by decide)
  have s10 := e 6 10 5 s6.1 s6.2 0 (by decide)
  intro t ht
  rw [Nat.zero_add]
  have : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a.symm
  · exact s1.2.symm
  · exact s2.2.symm
  · exact s3.2.symm
  · exact s4.2.symm
  · exact s5.2.symm
  · exact s6.2.symm
  · exact s7.2.symm
  · exact s8.2.symm
  · exact s9.2.symm
  · exact s10.2.symm

theorem pathFits {n s q : Nat} (p : Path n s q) :
    ∃ i, i < totalBlocks ∧ Fits n (block i) := by
  induction p with
  | root => exact ⟨0, by decide, rootFits⟩
  | @step n s q b p hb ih =>
    obtain ⟨i,hi,h⟩ := ih
    obtain ⟨rfl,rfl⟩ := (path _).unique p
    exact ⟨_, h.extend (checked allClosed hi) hb⟩

theorem covered (n : Nat) : ∃ i, i < totalBlocks ∧ Fits n (block i) := pathFits (path n)
end
end Wythoff
