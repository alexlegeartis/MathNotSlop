import Exception

namespace EisensteinCongruence

structure State where
  d : Nat
  m : Nat
  a : Nat
  xm : Nat
  x : Nat
  ym : Nat
  y : Nat
  deriving DecidableEq

def PellMod : Nat := P*P
def PellRoot : Nat := 18218515

def next (s : State) : State :=
  let m := s.d*s.a-s.m
  let d := (P-m*m)/s.d
  let a := (PellRoot+m)/d
  ⟨d,m,a,s.x,(s.a*s.x+s.xm)%PellMod,s.y,(s.a*s.y+s.ym)%PellMod⟩

def pellLoop (s : State) (steps fuel : Nat) : Nat × State :=
  match fuel with
  | 0 => (steps,s)
  | fuel+1 =>
    let t := next s
    if t.d=1 && t.m=PellRoot then (steps+1,t)
    else pellLoop t (steps+1) fuel

def replay : Nat × State := pellLoop ⟨1,0,PellRoot,0,1,1,0⟩ 0 4500000

theorem root_lower : PellRoot^2 ≤ P := by decide
theorem root_upper : P < (PellRoot+1)^2 := by decide

#eval (replay.1, replay.2.x, replay.2.y)
end EisensteinCongruence
