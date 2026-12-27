import Lean.CoreM

/-! Inspect the standard axioms used across the selected proof dependencies.
This standalone program reads a built library. It is not imported by the proofs
and does not recheck terms. See the separate kernel and source replay commands. -/

open Lean

def roots : List Name := [
  `Katz.Twist.prescribed_ricci_flow, `Katz.Twist.half_turn_decay,
  `DifferentialGeometry.RicciFlow.ricci_flow_short_time_existence,
  `Katz.Twist.normal_iff, `Katz.Twist.rot_plane, `Katz.sharp_length_bound ]

def selectConstants (env : Environment) : IO (Std.HashMap Name ConstantInfo) := do
  let mut selected : Std.HashMap Name ConstantInfo := {}
  let mut todo := roots ++ [`Quot, `Quot.mk, `Quot.lift, `Quot.ind, `Eq]
  while !todo.isEmpty do
    let x := todo.head!
    todo := todo.tail!
    if selected.contains x then continue
    let some ci := env.find? x | throw (IO.userError s!"missing {x}")
    selected := selected.insert x ci
    for dep in ci.getUsedConstantsAsSet do
      todo := dep :: todo
    match ci with
    | .inductInfo i => todo := i.all ++ i.ctors ++ todo
    | .recInfo i => todo := i.all ++ todo
    | .ctorInfo i => todo := i.induct :: todo
    | .axiomInfo _ =>
      IO.println s!"Primitive assumption {x}"
      unless [`propext, `Classical.choice, `Quot.sound].contains x do
        throw (IO.userError s!"Unexpected assumption {x}")
    | _ => pure ()
  return selected

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Katz}] {}
  let selected ← selectConstants env
  IO.println s!"Inspected {selected.size} declarations for {roots.length} results."
