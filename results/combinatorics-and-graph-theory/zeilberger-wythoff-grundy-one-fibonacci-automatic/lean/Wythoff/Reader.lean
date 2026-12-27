import Wythoff.Algorithm
import Wythoff.Plans

namespace Wythoff

/-- Synchronous reading, padding the shorter input on the most significant
side. Both lists are stored least significant digit first. -/
def scan : Word → Word → Nat
  | [], [] => 0
  | i::w, [] => delta (scan w []) i.toNat 0
  | [], j::z => delta (scan [] z) 0 j.toNat
  | i::w, j::z => delta (scan w z) i.toNat j.toNat

private theorem legal_bit {i w} (h : valid (i::w)) :
    i.toNat < width (Q (value w)) := by
  rw [valid] at h
  rw [← (read_correct h.1).2]
  have hw := row_ok (read_path h.1).1.bound
  cases i with
  | false => exact hw.1
  | true =>
    have : width (run w) ≠ 1 := fun he => h.2 rfl ((read_path h.1).2.mpr he)
    have := hw.1
    exact show 1 < width (run w) by omega

private theorem value_cons {i : Bool} {w : Word} (h : valid w) :
    value (i::w) = S (value w) + i.toNat := by
  rw [← (read_correct h).1]
  simp [value, shifted, weigh]

theorem scan_run {w z : Word} (hw : valid w) (hz : valid z) :
    Run (value w) (value z) (scan w z) := by
  induction w,z using scan.induct with
  | case1 => rw [scan]; exact .root
  | case2 i w ih =>
    have h := legal_bit hw
    rw [valid] at hw
    have t := (ih hw.1 hz).step h (row_ok (q_lt _)).1
    change Run _ (S 0+0) _ at t
    rw [S_zero] at t
    rw [scan,value_cons hw.1]
    exact t
  | case3 j z ih =>
    have h := legal_bit hz
    rw [valid] at hz
    have t := (ih hw hz.1).step (row_ok (q_lt _)).1 h
    change Run (S 0+0) _ _ at t
    rw [S_zero] at t
    rw [scan,value_cons hz.1]
    exact t
  | case4 i w j z ih =>
    have hx := legal_bit hw
    have hy := legal_bit hz
    rw [valid] at hw hz
    rw [scan,value_cons hw.1,value_cons hz.1]
    exact (ih hw.1 hz.1).step hx hy

def recognize (x y : Nat) := final (scan (digits x) (digits y))

/-- Any valid words, including leading zero padding. -/
theorem scan_correct {w z : Word} (hw : valid w) (hz : valid z) :
    final (scan w z) = true ↔ G (value w) (value z) = 1 := by
  rw [(layers _ _).2, ← accept_iff]
  have hr := scan_run hw hz
  constructor
  · intro h; exact ⟨_,hr,h⟩
  · rintro ⟨p,h,hp⟩; rw [hr.unique h]; exact hp

end Wythoff
