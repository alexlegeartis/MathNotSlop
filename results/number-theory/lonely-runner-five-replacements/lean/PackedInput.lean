import PackedProof
import LonelyRunnerCover

namespace OSP.LonelyRunner

def rowFor (avail : Array Nat) (i : Nat) : Array Nat :=
  avail.filter (·.testBit i)

theorem no_cover_of_packed_false (avail : Array Nat) (k u : Nat)
    (h : searchPacked (rowFor avail) k u = false) : ¬ coversBits avail k u := by
  intro hc
  have ht := packed_complete avail (rowFor avail)
    (fun i v hv hb => Array.mem_filter.mpr ⟨hv,hb⟩) k u hc
  simp [h] at ht

private def pushBit (b : Bool) (x : Nat) : Nat := 2*x + b.toNat

@[simp] private theorem pushBit_zero (b : Bool) (x : Nat) : (pushBit b x).testBit 0 = b := by
  cases b <;> simp [pushBit, Nat.testBit_zero] <;> omega

@[simp] private theorem pushBit_succ (b : Bool) (x i : Nat) :
    (pushBit b x).testBit (i+1) = x.testBit i := by
  rw [Nat.testBit_succ]
  congr 1
  cases b <;> simp [pushBit] <;> omega

def encodeMask (pred : Nat × Nat → Bool) : List (Nat × Nat) → Nat
 | [] => 0
 | x :: xs => pushBit (pred x) (encodeMask pred xs)

theorem test_encode (pred : Nat × Nat → Bool) (ts : List (Nat × Nat)) (j : Nat)
    (hj : j < ts.length) : (encodeMask pred ts).testBit j = pred ts[j] := by
  induction ts generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => change (pushBit (pred x) (encodeMask pred xs)).testBit 0 = pred x; exact pushBit_zero _ _
    | succ j =>
      have h : j < xs.length := by simpa using hj
      simpa [encodeMask] using ih j h

theorem test_encode_high (pred : Nat × Nat → Bool) (ts : List (Nat × Nat)) (j : Nat)
    (hj : ts.length ≤ j) : (encodeMask pred ts).testBit j = false := by
  induction ts generalizing j with
  | nil => simp [encodeMask]
  | cons x xs ih =>
    cases j with
    | zero => simp at hj
    | succ j =>
      have h : xs.length ≤ j := by simpa using hj
      simpa [encodeMask] using ih j h

def allowedCode (ts : List (Nat × Nat)) : Array Nat :=
  (externalSpeeds.map (fun v => encodeMask (badTime v) ts)).toArray

def inputCode (baseline : List Nat) (ts : List (Nat × Nat)) : Nat :=
  encodeMask (fun t => !(baseline.any (fun v => badTime v t))) ts

theorem packed_input_sufficient (baseline : List Nat) (ts : List (Nat × Nat)) (k : Nat)
    (h : searchPacked (rowFor (allowedCode ts)) k (inputCode baseline ts) = false) :
    ¬ covers badTime externalSpeeds k (survivors baseline ts) := by
  intro hc
  apply no_cover_of_packed_false _ _ _ h
  obtain ⟨use,huse,ha,hc⟩ := hc
  let code := fun v => encodeMask (badTime v) ts
  refine ⟨use.map code, by simpa using huse, ?_, ?_⟩
  · intro c hm
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
    simpa [allowedCode, code] using
      (List.mem_map.mpr ⟨v,ha v hv,rfl⟩ : code v ∈ externalSpeeds.map code)
  · intro j hj
    have hidx : j < ts.length := by
      by_contra hn
      have hh := test_encode_high (fun t => !(baseline.any (fun v => badTime v t))) ts j (Nat.le_of_not_gt hn)
      change (encodeMask _ ts).testBit j = true at hj
      simp [hh] at hj
    have hsurv : ts[j] ∈ survivors baseline ts := by
      have hh := test_encode (fun t => !(baseline.any (fun v => badTime v t))) ts j hidx
      change (encodeMask _ ts).testBit j = true at hj
      simp only [hj] at hh
      exact List.mem_filter.mpr ⟨List.getElem_mem hidx,hh.symm⟩
    obtain ⟨v,hv,hbad⟩ := hc ts[j] hsurv
    refine ⟨code v,List.mem_map.mpr ⟨v,hv,rfl⟩,?_⟩
    change (encodeMask (badTime v) ts).testBit j = true
    rw [test_encode _ _ j hidx]
    exact hbad

end OSP.LonelyRunner
#print axioms OSP.LonelyRunner.packed_input_sufficient

namespace OSP.LonelyRunner

def memoRows (avail : Array Nat) (n : Nat) : Array (Array Nat) :=
  (Array.range n).map (rowFor avail)

def lookupRow (avail : Array Nat) (n : Nat) (i : Nat) : Array Nat :=
  let rows := memoRows avail n
  if h : i < rows.size then rows[i] else rowFor avail i

theorem lookupRow_eq (avail : Array Nat) (n : Nat) :
    lookupRow avail n = rowFor avail := by
  funext i
  simp [lookupRow, memoRows]

end OSP.LonelyRunner
