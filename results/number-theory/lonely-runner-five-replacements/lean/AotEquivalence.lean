import NativeCore
import Reduced

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace OSP.LonelyRunner

private theorem eqMask (f : Nat × Nat → Bool) (ts : List (Nat × Nat)) :
    LonelyRunnerAOT.encodeMask f ts = encodeMask f ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [LonelyRunnerAOT.encodeMask, encodeMask]
    exact congrArg (fun m => 2 * m + (f t).toNat) ih

private theorem eqAllowed (ts : List (Nat × Nat)) :
    LonelyRunnerAOT.allowedCode ts = allowedCode ts := by
  unfold LonelyRunnerAOT.allowedCode allowedCode
  have he : LonelyRunnerAOT.externalSpeeds = externalSpeeds := rfl
  rw [he]
  simp only [eqMask]
  rfl

private theorem eqInput (b : List Nat) (ts : List (Nat × Nat)) :
    LonelyRunnerAOT.inputCode b ts = inputCode b ts := by
  unfold LonelyRunnerAOT.inputCode inputCode
  rw [eqMask]
  rfl

private theorem eqMemo (a : Array Nat) (n : Nat) :
    LonelyRunnerAOT.memoRows a n = memoRows a n := rfl

private theorem eqSearch (row : Nat → Array Nat) (k u : Nat) :
    LonelyRunnerAOT.searchFast row k u = searchFast row k u := by
  induction k generalizing u with
  | zero => simp [LonelyRunnerAOT.searchFast,searchFast]
  | succ k ih =>
    cases k with
    | zero => simp [LonelyRunnerAOT.searchFast,searchFast]
    | succ k =>
      by_cases h : u = 0
      · simp [LonelyRunnerAOT.searchFast,searchFast,h]
      · simp only [LonelyRunnerAOT.searchFast,searchFast,h,↓reduceIte]
        congr 1
        funext v
        exact ih (clearMask u v)

private theorem eqRun (ts : List (Nat × Nat)) (b : List Nat) (k : Nat) :
    LonelyRunnerAOT.runPacked ts b k = runPacked ts b k := by
  unfold LonelyRunnerAOT.runPacked runPacked
  simp only [eqAllowed, eqMemo, eqInput, eqSearch]
  rfl

private theorem eqPrefix (rm : List Nat) :
    LonelyRunnerAOT.prefixTimes rm = prefixTimes rm := rfl

private theorem eqCheck (rm : List Nat) :
    LonelyRunnerAOT.checkReduced rm = checkReduced rm := by
  unfold LonelyRunnerAOT.checkReduced checkReduced
  simp only [eqRun,eqPrefix]
  rfl

theorem identical_native_checker : LonelyRunnerAOT.verifyReduced = verifyReduced := by
  unfold LonelyRunnerAOT.verifyReduced verifyReduced
  have hs : ∀ l k, LonelyRunnerAOT.sublistsThrough l k = sublistsThrough l k := by
    intro l
    induction l with
    | nil => intro k; rfl
    | cons hd tl ih =>
      intro k
      cases k <;> simp [LonelyRunnerAOT.sublistsThrough,sublistsThrough,ih]
  have ho : LonelyRunnerAOT.original = original := rfl
  have he : LonelyRunnerAOT.checkReduced = checkReduced := funext eqCheck
  rw [hs, ho, he]

end OSP.LonelyRunner
