import PackedProof

namespace OSP.LonelyRunner

def searchFast (row : Nat → Array Nat) : Nat → Nat → Bool
  | k, u =>
    if u = 0 then true else
    match k with
    | 0 => false
    | 1 => (row u.log2).any (fun v => decide ((u &&& v) = u))
    | n + 2 => (row u.log2).any (fun v => searchFast row (n+1) (clearMask u v))

theorem clear_eq_zero_iff_and (u v : Nat) :
    clearMask u v = 0 ↔ (u &&& v) = u := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    have e := congrArg (fun z : Nat => z.testBit j) h
    simp only [clearBit,Nat.zero_testBit] at e
    simp only [Nat.testBit_and]
    cases hu : u.testBit j <;> cases hv : v.testBit j <;> simp_all
  · intro h
    simp [clearMask, h]

theorem searchFast_eq (row : Nat → Array Nat) (k u : Nat) :
    searchFast row k u = searchPacked row k u := by
  induction k generalizing u with
  | zero => simp [searchFast,searchPacked]
  | succ k ih =>
    cases k with
    | zero =>
      by_cases h : u = 0
      · simp [searchFast,searchPacked,h]
      · simp only [searchFast,searchPacked,h,↓reduceIte]
        congr 1
        funext v
        simp [clear_eq_zero_iff_and]
    | succ k =>
      by_cases h : u = 0
      · simp [searchFast,searchPacked,h]
      · simp only [searchFast,searchPacked,h,↓reduceIte]
        congr 1
        funext v
        exact ih _

end OSP.LonelyRunner
#print axioms OSP.LonelyRunner.searchFast_eq
