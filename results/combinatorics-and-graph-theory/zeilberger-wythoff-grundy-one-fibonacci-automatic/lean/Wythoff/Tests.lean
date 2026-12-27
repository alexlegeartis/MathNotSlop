import Wythoff.Blocks

namespace Wythoff

/- g=false means the zero family, g=true the candidate one family.
   Bias the two corrections by 2 and 4 to work entirely in Nat. -/
def oa (g : Bool) (q : Nat) := (if g then plusA q + 1 else 2) - eps q
def od (g : Bool) (q : Nat) := if g then plusD q else 4
def left (g : Bool) (w k : Nat) := span w k + oa g (atQ w k)
def diff (g : Bool) (w k : Nat) := k + od g (atQ w k)
def right (g : Bool) (w k : Nat) := left g w k + diff g w k

def count (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => count p k + (p k).toNat

/-- Check a diagonal of difference n+t in the block starting at n. -/
def diagonalTest (w t : Nat) := count (fun i => diff true w i == t+4) 7 == 1

/-- Check the coordinate S(n)+n+t. The left endpoints use the zero child
block starting at S(n). Count an equal-endpoint pair just once at the origin. -/
def rowTest (g small : Bool) (w t : Nat) :=
  count (fun i => left g (block (dest w 0)) i == t+2) 11 +
  count (fun i => right g w i == t+6 && (!small || 4 < diff g w i)) 11 == 1

/-- Only the next six indices could create an inversion. In such a case
either the crossing is a zero position or the preceding pair covers it. -/
def crossTest (w k j : Nat) :=
  let v := diff true w j
  diff true w k ≤ v ||
    (4 ≤ v && v < 15 &&
      (left true w k == left false w (v-4) ||
        (0 < k && left true w k + v == right true w (k-1))))

def localTest (w k : Nat) :=
  let v := diff true w k
  4 ≤ v && v < 15 && left true w k != left false w (v-4) &&
    every (fun t => crossTest w k (k+1+t)) 6

def checkLocal (w : Nat) :=
  left true w 0 < left true w 1 && left false w 0 < left false w 1 &&
  diagonalTest w 2 && localTest w 4

def checkRows (g : Bool) (w : Nat) :=
  every (fun t => rowTest g false w (span w 2 + 2 + t)) (width (atQ w 2) + 1)

def checkStart (w : Nat) :=
  every (diagonalTest w) 2 && every (localTest w) 4 &&
  every (rowTest true true w) 5 && every (rowTest false true w) 5

theorem atStart : checkStart (block 0) = true := by decide +kernel

def verify (i : Nat) := checkLocal (block i) && checkRows true (block i) && checkRows false (block i)

def batch (k : Nat) := every (fun j => verify (k*64+j)) 64
def finalBatch := every (fun j => verify (15*64+j)) (totalBlocks - 15*64)
end Wythoff
