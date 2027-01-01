import Std
namespace Poz.Ex43
-- 0 star, 1 A, 2 B, 3 C
def teams : List (List Nat) :=
  [[1,1,0,0,1,2],[1,1,0,1,2],[1,1,1,0,1,2],[1,1,0,1,1,2],[1,1,1,1,2],[1,1,1,1,1,2]]
def pay : List Nat → List Nat → Nat
 | [], _ => 1
 | _::_, [] => 0
 | x::xs, y::ys => (if y == 0 then 1 else if x == y then 3 else 0)*pay xs ys
def row (w : List Nat) := teams.map fun t =>
  ((List.range (min w.length t.length)).map fun i =>
    pay (w.drop (w.length-(i+1))) t).sum
def reps : List (List Nat) :=
  [[1,1,2,2,1,2],[1,1,2,1,2],[1,1,1,2,1,2],[1,1,2,1,1,2],[1,1,1,1,2],[1,1,1,1,1,2]]
set_option maxHeartbeats 800000 in
example : reps.map row = [[81,0,0,0,0,0],[0,81,0,0,0,0],[81,81,243,0,0,0],
 [90,9,0,252,0,0],[18,90,27,9,243,0],[99,90,270,252,243,729]] := by decide
example : (81:Nat)*81*243*252*243*729 = 71172243193212 := by decide
end Poz.Ex43
