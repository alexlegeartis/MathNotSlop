import PackedBox
import CapDispatch
namespace OSP.Furedi

def ann5 (l a b : ℤ) := wins (a^2+cdiv (8*61*annW b*annH l b) 100+7*b^2)
def leaf5 (l u : B4) : Bool :=
  ann5 (max 0 l.a) u.a u.b ||
    caps5 (max 0 l.a) (max 0 l.b) (max 0 l.c) (max 0 l.d) u.a u.b u.c u.d

def B4.paid5 (l u : Bound 4) : Prop :=
  leaf5 (B4.make l) (B4.make u) = true

def B4.check5 : Nat → B4 → B4 → Bool
  | 0,_,_ => false
  | f+1,l0,u0 =>
    let l := l0.low
    let u := u0.high
    match B4.emptyIdx l u with
    | some _ => true
    | none =>
      if leaf5 l u then true else
        let i := B4.splitIdx l u
        let m := (l.read i + u.read i)/2
        if l.read i < m && m < u.read i then
          B4.check5 f l (u.set i m) && B4.check5 f (l.set i m) u
        else false

theorem B4.checked5_sound (f : Nat) (l u : B4) (h : B4.check5 f l u = true) :
    Covered B4.paid5 l.read u.read := by
  induction f generalizing l u with
  | zero => simp [B4.check5] at h
  | succ f ih =>
    apply Covered.tightenL 2 3 (by decide)
    apply Covered.tightenL 1 2 (by decide)
    apply Covered.tightenL 0 1 (by decide)
    apply Covered.tightenU 0 1 (by decide)
    apply Covered.tightenU 1 2 (by decide)
    apply Covered.tightenU 2 3 (by decide)
    rw [← B4.low_read, ← B4.high_read]
    rw [B4.check5] at h
    generalize he : B4.emptyIdx l.low u.high = e at h
    cases e with
    | some i =>
      unfold B4.emptyIdx at he
      have hn := List.find?_some he
      exact .empty i (of_decide_eq_true hn)
    | none =>
      generalize hl : leaf5 l.low u.high = a at h
      cases a with
      | true => exact .terminal (by simp [B4.paid5, B4.mk_read, hl])
      | false =>
        simp at h
        have left := ih _ _ h.2.1
        have right := ih _ _ h.2.2
        rw [B4.read_set] at left right
        exact .split _ _ left right

set_option maxHeartbeats 0 in
theorem packedChecked5 : B4.check5 65 packedLo packedHi = true := by native_decide

theorem paidRootCovers5 {P : Point 4 → Prop}
    (valid : ∀ l u, B4.paid5 l u → ∀ x, InBox l u x → After x → P x)
    (x : Point 4) (hx : InBox packedLo.read packedHi.read x) (ho : After x) :
    P x :=
  (B4.checked5_sound 65 packedLo packedHi packedChecked5).sound valid x hx ho


#print axioms paidRootCovers5
end OSP.Furedi
