import BoxSound
import FurediReplay

namespace OSP.Furedi

structure B4 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def B4.arr (x : B4) : Array ℤ := #[x.a,x.b,x.c,x.d]
def B4.readNat (x : B4) (i : ℕ) : ℤ :=
  if i = 0 then x.a else if i = 1 then x.b else if i = 2 then x.c else x.d
def B4.read (x : B4) : Bound 4 := fun i => x.readNat i.val
def B4.make (x : Bound 4) : B4 := ⟨x 0,x 1,x 2,x 3⟩
def B4.set (x : B4) (i : Fin 4) (m : ℤ) : B4 :=
  if i.val = 0 then {x with a:=m} else if i.val = 1 then {x with b:=m}
  else if i.val = 2 then {x with c:=m} else {x with d:=m}
def B4.low (x : B4) : B4 :=
  let cc := max x.c x.d
  let bb := max x.b cc
  ⟨max x.a bb,bb,cc,x.d⟩
def B4.high (x : B4) : B4 :=
  let bb := min x.b x.a
  let cc := min x.c bb
  ⟨x.a,bb,cc,min x.d cc⟩

private theorem four_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  simp only [Fin.ext_iff]
  omega

theorem B4.read_set (x : B4) (i : Fin 4) (m : ℤ) :
    (x.set i m).read = Function.update x.read i m := by
  funext j
  rcases four_cases i with h|h|h|h <;> subst i <;>
    rcases four_cases j with h|h|h|h <;> subst j <;> rfl

theorem B4.low_read (x : B4) :
    x.low.read = tightLo (tightLo (tightLo x.read 2 3) 1 2) 0 1 := by
  funext i
  rcases four_cases i with h|h|h|h <;> subst i <;> rfl

theorem B4.high_read (x : B4) :
    x.high.read = tightHi (tightHi (tightHi x.read 0 1) 1 2) 2 3 := by
  funext i
  rcases four_cases i with h|h|h|h <;> subst i <;> rfl

theorem B4.mk_read (x : B4) : B4.make x.read = x := by cases x; rfl

def B4.paid (l u : Bound 4) : Prop :=
  (leaf (B4.make l).arr (B4.make u).arr).isSome

def B4.emptyIdx (l u : B4) : Option (Fin 4) :=
  [0,1,2,3].find? (fun i => u.read i < l.read i)
def B4.splitIdx (l u : B4) : Fin 4 :=
  [1,2,3].foldl (fun j i => if u.read i-l.read i > u.read j-l.read j then i else j) 0

def B4.check : Nat → B4 → B4 → Bool
  | 0,_,_ => false
  | f+1,l0,u0 =>
    let l := l0.low
    let u := u0.high
    match B4.emptyIdx l u with
    | some _ => true
    | none =>
      match leaf l.arr u.arr with
      | some _ => true
      | none =>
        let i := B4.splitIdx l u
        let m := (l.read i + u.read i)/2
        if l.read i < m && m < u.read i then
          B4.check f l (u.set i m) && B4.check f (l.set i m) u
        else false

theorem B4.checked_sound (f : Nat) (l u : B4) (h : B4.check f l u = true) :
    Covered B4.paid l.read u.read := by
  induction f generalizing l u with
  | zero => simp [B4.check] at h
  | succ f ih =>
    apply Covered.tightenL 2 3 (by decide)
    apply Covered.tightenL 1 2 (by decide)
    apply Covered.tightenL 0 1 (by decide)
    apply Covered.tightenU 0 1 (by decide)
    apply Covered.tightenU 1 2 (by decide)
    apply Covered.tightenU 2 3 (by decide)
    rw [← B4.low_read, ← B4.high_read]
    rw [B4.check] at h
    generalize he : B4.emptyIdx l.low u.high = e at h
    cases e with
    | some i =>
      unfold B4.emptyIdx at he
      have hn := List.find?_some he
      exact .empty i (of_decide_eq_true hn)
    | none =>
      generalize hl : leaf l.low.arr u.high.arr = a at h
      cases a with
      | some w => exact .terminal (by simp [B4.paid, B4.mk_read, hl])
      | none =>
        simp at h
        have left := ih _ _ h.2.1
        have right := ih _ _ h.2.2
        rw [B4.read_set] at left right
        exact .split _ _ left right

def packedLo : B4 := ⟨0,0,0,0⟩
def packedHi : B4 := ⟨N,N,N,N⟩

set_option maxHeartbeats 0 in
theorem packedChecked : B4.check 65 packedLo packedHi = true := by native_decide

theorem paidRootCovers {P : Point 4 → Prop}
    (valid : ∀ l u, B4.paid l u → ∀ x, InBox l u x → After x → P x)
    (x : Point 4) (hx : InBox packedLo.read packedHi.read x) (ho : After x) :
    P x :=
  (B4.checked_sound 65 packedLo packedHi packedChecked).sound valid x hx ho

#print axioms B4.checked_sound
#print axioms paidRootCovers
end OSP.Furedi
