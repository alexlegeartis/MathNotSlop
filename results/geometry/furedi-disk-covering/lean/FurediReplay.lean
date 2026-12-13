import Mathlib.Data.Nat.Sqrt
namespace OSP.Furedi

def N : Int := 2^24
def N2 : Int := N*N

def cdiv (a b : Int) : Int := -((-a)/b)
def fsqrt (a : Int) : Int := (Nat.sqrt a.toNat : Int)
def csqrt (a : Int) : Int :=
  let r := fsqrt a
  if r*r = a then r else r+1
def ucos (a : Int) : Int := csqrt (N2-a*a)
def gridBudget : ℤ := 689613632695190
def wins (a : Int) : Bool := a < gridBudget

def rect (w' h' x : Int) : Int :=
  let w := max w' h'
  let h := min w' h'
  let y := cdiv (99*x) 70
  let a := cdiv (w*(h+y)+h*min h y) 2
  let b := if 24*w ≥ 25*h then cdiv (w*w+2*h*h) 4 else cdiv (195*w*w) 256
  let t := max h (cdiv (27*x) 25)
  let c := cdiv (195*t*max w t) 256
  let u := max h (cdiv (8*x) 3)
  let d := cdiv (61*u*max w u) 100
  min (min a b) (min c d)

def pairs (L : Array Int) : List (Int × Int) :=
  let p := ucos L[0]!
  let q := ucos L[1]!
  let r := ucos L[2]!
  let s := ucos L[3]!
  let c := cdiv (p*q-L[0]!*L[1]!) N
  let e := cdiv (r*s-L[2]!*L[3]!) N
  [(N,N),(p,N),(c,N),(c,r),(c,e)]

def capLeaf (L U : Array Int) : List (Int × Int) → Nat → Int → Option Int
  | [],_,_ => none
  | (a,b)::es,j,S =>
    let x := U[min j 3]!
    let h := a+b
    if h ≤ 0 then some 0 else
    let w := 2 * ucos (max 0 (max (-a) (-b)))
    let bd := S+rect w h x
    if wins bd then some bd else
    let dw := if j<4 && 2*L[j]! ≥ h then fsqrt (4*L[j]!^2-h*h) else 0
    if w ≤ dw then some 0 else
    let shave := S + x*x + rect (w-dw) h U[min (j+1) 3]!
    if 0 < dw && wins shave then some shave else capLeaf L U es (j+1) (S+x*x)

def leaf (L U : Array Int) : Option Int :=
  let w := max (cdiv (23*N) 30) (cdiv (8*U[1]!) 3)
  let h := max (cdiv (13*N-12*L[0]!) 13) (cdiv (8*U[1]!) 3)
  let q := U[0]!^2+cdiv (8*61*w*h) 100+7*U[1]!^2
  if wins q then some q else capLeaf L U (pairs L) 0 0

def refineLo (L : Array Int) : Array Int := Id.run do
  let mut L := L
  for i in [2,1,0] do
    L := L.set! i (max L[i]! L[i+1]!)
  return L

def refineHi (U : Array Int) : Array Int := Id.run do
  let mut U := U
  for i in [1,2,3] do
    U := U.set! i (min U[i]! U[i-1]!)
  return U

def longest (L U : Array Int) : Nat :=
  [1,2,3].foldl (fun j i => if U[i]!-L[i]! > U[j]!-L[j]! then i else j) 0

structure Totals where
  visits : Nat := 0
  leaves : Nat := 0
  depth : Nat := 0
  pruned : Nat := 0
  weight : Int := 0
  deriving Repr, DecidableEq

def Totals.combine (a b : Totals) : Totals :=
  ⟨1+a.visits+b.visits,a.leaves+b.leaves,1+max a.depth b.depth,a.pruned+b.pruned,max a.weight b.weight⟩

def certificate : Nat → Array Int → Array Int → Option Totals
  | 0,_,_ => none
  | f+1,L',U' =>
    let L := refineLo L'
    let U := refineHi U'
    if [0,1,2,3].any (fun i => L[i]! > U[i]!) then some { pruned := 1 } else
    match leaf L U with
    | some w => some {visits := 1, leaves := 1, weight := w}
    | none =>
      let i := longest L U
      let mid := (L[i]!+U[i]!)/2
      if L[i]!<mid && mid<U[i]! then do
        let a ← certificate f L (U.set! i mid)
        let b ← certificate f (L.set! i mid) U
        return a.combine b
      else none

def main := certificate 65 #[0,0,0,0] #[N,N,N,N]
#eval main
set_option maxHeartbeats 0 in
theorem checked : main = some ⟨57723,28862,37,0,689613632695189⟩ := by native_decide
#print axioms checked
end OSP.Furedi
