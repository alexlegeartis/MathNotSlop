import Wythoff.PairData
import Wythoff.Digits

namespace Wythoff

/- The symmetric two-track machine. 825 denotes an omitted transition
to a permanent rejecting sink. -/
def delta (p x y : Nat) :=
  if p < 825 then (machine p >>> (10*(2*x+y))) % 1024 else 825
def final (p : Nat) : Bool := p < 825 && (machine p >>> 50) == 1
def flip (p : Nat) := if p < 825 then (machine p >>> 40) % 1024 else 825

def flipTest (p : Nat) :=
  flip p < 825 && final (flip p) == final p &&
  every (fun x => every (fun y => delta (flip p) y x == flip (delta p x y)) 2) 2

/-- A zone lists possible live states for a given first input track.
On each first digit, the slot reached on a live transition records
its old slot and second digit, certifying injectivity. -/
def size (i : Nat) := zone i % 16
def slot (i k : Nat) := (slots i >>> (10*k)) % 1024
def accepting (i : Nat) := (zone i >>> 4) % 16
def nextZone (i x : Nat) := (zone i >>> (8+10*x)) % 1024
def target (i x k y : Nat) := (edge (2*i+x) >>> (4*(2*k+y))) % 16
def source (i x l : Nat) := (edge (2*i+x) >>> (72+5*l)) % 32

def edgeTest (i k x y : Nat) :=
  let j := nextZone i x
  let l := target i x k y
  let p := delta (slot i k) x y
  825 ≤ p || (j < zones && l < size j && slot j l == p && source i x l == 2*k+y)

def zoneTest (i : Nat) :=
  every (fun k =>
    (!final (slot i k) || k == accepting i) &&
    every (fun x => every (edgeTest i k x) 2) 2) (size i)

/- Plans are small lists of witnesses relative to a prefix n. The four
residuals are x-S(n), S(x)-Z(n), y-Z(n), S(y)-S(Z(n)), biased by 16.
The high bits are the last digits and the two-track state. -/
def label (i : Nat) := plan i % 256
def lengthP (i : Nat) := (plan i >>> 8) % 16
def nextP (i b : Nat) := (plan i >>> (12+8*b)) % 256
def item (i k : Nat) := entry (16*i+k)
def back (i b k : Nat) := (hints (2*i+b) >>> (4*k)) % 16
def rx (e : Nat) := e % 32
def sx (e : Nat) := (e >>> 5) % 32
def ry (e : Nat) := (e >>> 10) % 32
def sy (e : Nat) := (e >>> 15) % 32
def lx (e : Nat) := (e >>> 20) % 2
def ly (e : Nat) := (e >>> 21) % 2
def state (e : Nat) := e >>> 22

def forwardTest (e f b : Nat) :=
  let x := lx f
  let y := ly f
  lx e + x < 2 && ly e + y < 2 &&
  rx f + 2*b == sx e + x && sx f + 16 + 3*b == rx e + sx e + 2*x &&
  ry f + 3*b == sy e + y && sy f + 16 + 5*b == ry e + sy e + 2*y &&
  state f == delta (state e) x y

def branchTest (i b : Nat) :=
  let j := nextP i b
  j < plans && label j == go (label i) b &&
  every (fun k => back i b k < lengthP i &&
    forwardTest (item i (back i b k)) (item j k) b) (lengthP j)

def planTest (i : Nat) :=
  let e := item i 0
  let q := label i
  0 < lengthP i && final (state e) &&
  rx e + 2 == 16 + (plusA q + 1 - eps q) &&
  ry e + 4 == rx e + plusD q &&
  every (branchTest i) (width q)

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

theorem flips : every flipTest 825 = true := by decide +kernel
theorem plans_ok : every planTest plans = true := by decide +kernel
theorem zones_ok : every zoneTest zones = true := by decide +kernel
end Wythoff
