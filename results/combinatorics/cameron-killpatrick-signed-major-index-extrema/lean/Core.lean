import Mathlib.Tactic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Card

namespace SignedExtrema

/-- A true sign is barred. Heights are in 0,...,m. -/
abbrev Choice (m : ℕ) := Bool × Fin (m+1)
/-- Pattern (ascending absolute labels, old/smaller sign, new/larger sign). -/
abbrev Pattern := Bool × Bool × Bool
/-- Requested extremum (sign, maximum?). -/
abbrev Request := Bool × Bool

def requested (p : Pattern) : Request := (p.2.1, p.1)
def requests (S : Finset Pattern) : Finset Request := S.image requested

def allowedHeight {m : ℕ} (a : Choice m) : Prop := a.1 = true → 0 < a.2.val

def before {m : ℕ} (old new : Choice m) : Prop :=
  new.2.val < old.2.val ∨ (old.2.val = new.2.val ∧ old.1 = false)

def pairGood {m : ℕ} (S : Finset Pattern) (old new : Choice m) : Prop :=
  (before old new → (true,old.1,new.1) ∉ S) ∧
  (¬ before old new → (false,old.1,new.1) ∉ S)

/-- Histories use newest (largest absolute label) first. -/
def good {m : ℕ} (S : Finset Pattern) : List (Choice m) → Prop
  | [] => True
  | a :: h => good S h ∧ allowedHeight a ∧ ∀ b ∈ h, pairGood S b a

theorem pairGood_iff {m : ℕ} (S : Finset Pattern) (old new : Choice m) :
    pairGood S old new ↔
      ∀ p ∈ S, p.2.1 = old.1 → p.2.2 = new.1 →
        (if p.1 then old.2.val + (if old.1 then 0 else 1) ≤ new.2.val
         else new.2.val + (if old.1 then 1 else 0) ≤ old.2.val) := by
  have hAsc : ¬ before old new ↔
      old.2.val + (if old.1 then 0 else 1) ≤ new.2.val := by
    cases h : old.1 <;> simp [before,h] <;> omega
  have hDesc : before old new ↔
      new.2.val + (if old.1 then 1 else 0) ≤ old.2.val := by
    cases h : old.1 <;> simp [before,h] <;> omega
  constructor
  · rintro ⟨ha,hd⟩ ⟨u,s,t⟩ hp hs ht
    simp at hs ht
    subst s
    subst t
    cases u
    · simp only [Bool.false_eq_true,if_false]
      exact hDesc.mp (Classical.byContradiction (fun hn => hd hn hp))
    · simp only [if_true]
      exact hAsc.mp (fun hc => ha hc hp)
  · intro h
    constructor
    · intro hb hp
      exact (hAsc.mpr (h (true,old.1,new.1) hp rfl rfl)) hb
    · intro hb hp
      exact hb (hDesc.mpr (h (false,old.1,new.1) hp rfl rfl))

def combine {m : ℕ} (isMax : Bool) (a b : Fin (m+1)) :=
  if isMax then max a b else min a b

def addExt {m : ℕ} (r : Request) (a : Choice m) (e : Option (Fin (m+1))) :
    Option (Fin (m+1)) :=
  if a.1 = r.1 then
    some (match e with | none => a.2 | some b => combine r.2 a.2 b)
  else e

def extremum {m : ℕ} (r : Request) : List (Choice m) → Option (Fin (m+1))
  | [] => none
  | a :: l => addExt r a (extremum r l)

def State (S : Finset Pattern) (m : ℕ) := (↥(requests S)) → Option (Fin (m+1))
instance (S : Finset Pattern) (m : ℕ) : Fintype (State S m) := by
  unfold State
  infer_instance
instance (S : Finset Pattern) (m : ℕ) : DecidableEq (State S m) := by
  unfold State
  infer_instance

def stateOf {m : ℕ} (S : Finset Pattern) (l : List (Choice m)) : State S m :=
  fun r => extremum r.val l

def emptyState (S : Finset Pattern) (m : ℕ) : State S m := fun _ => none

def nextState {S : Finset Pattern} {m : ℕ} (s : State S m) (a : Choice m) :
    State S m := fun r => addExt r.val a (s r)

@[simp] theorem stateOf_nil {m : ℕ} (S : Finset Pattern) :
    stateOf S ([] : List (Choice m)) = emptyState S m := rfl
@[simp] theorem stateOf_cons {m : ℕ} (S : Finset Pattern)
    (a : Choice m) (l : List (Choice m)) :
    stateOf S (a::l) = nextState (stateOf S l) a := rfl

theorem req_mem {S : Finset Pattern} {p : Pattern} (hp : p ∈ S) :
    requested p ∈ requests S := Finset.mem_image.mpr ⟨p,hp,rfl⟩

theorem card_states (S : Finset Pattern) (m : ℕ) :
    Fintype.card (State S m) = (m+2) ^ (requests S).card := by
  unfold State
  simp

theorem requests_card_le (S : Finset Pattern) : (requests S).card ≤ S.card :=
  Finset.card_image_le

def extBound {m : ℕ} (r : Request) (x : ℕ) (e : Option (Fin (m+1))) : Prop :=
  match e with
  | none => True
  | some h =>
    if r.2 then h.val + (if r.1 then 0 else 1) ≤ x
    else x + (if r.1 then 1 else 0) ≤ h.val

theorem extBound_add {m : ℕ} (r : Request) (x : ℕ) (a : Choice m)
    (e : Option (Fin (m+1))) :
    extBound r x (addExt r a e) ↔ extBound r x e ∧
      (a.1 = r.1 → extBound r x (some a.2)) := by
  rcases r with ⟨sg,k⟩
  rcases a with ⟨sa,h⟩
  by_cases heq : sa = sg
  · subst sa
    cases e with
    | none => simp [addExt,extBound]
    | some b =>
      have hle := le_total h b
      rcases hle with hhb|hbh
      · have hn : h.val ≤ b.val := hhb
        cases sg <;> cases k <;>
          simp [addExt,extBound,combine,max_eq_right hhb,min_eq_left hhb] <;>
          omega
      · have hn : b.val ≤ h.val := hbh
        cases sg <;> cases k <;>
          simp [addExt,extBound,combine,max_eq_left hbh,min_eq_right hbh] <;>
          omega
  · simp [addExt,heq]

theorem extBound_iff {m : ℕ} (r : Request) (x : ℕ) (l : List (Choice m)) :
    extBound r x (extremum r l) ↔
      ∀ a ∈ l, a.1 = r.1 → extBound r x (some a.2) := by
  induction l with
  | nil => simp [extremum,extBound]
  | cons a l ih =>
    rw [extremum, extBound_add, ih]
    simp only [List.mem_cons]
    constructor
    · rintro ⟨hl,ha⟩ b (rfl|hb) h
      · exact ha h
      · exact hl b hb h
    · intro h
      exact ⟨fun b hb hs => h b (Or.inr hb) hs,fun hs => h a (Or.inl rfl) hs⟩

def admissible {S : Finset Pattern} {m : ℕ} (s : State S m) (a : Choice m) : Prop :=
  allowedHeight a ∧ ∀ p (hp : p ∈ S), p.2.2 = a.1 →
    extBound (requested p) a.2.val (s ⟨requested p,req_mem hp⟩)

theorem admissible_iff {m : ℕ} (S : Finset Pattern) (l : List (Choice m))
    (a : Choice m) :
    admissible (stateOf S l) a ↔
      allowedHeight a ∧ ∀ b ∈ l, pairGood S b a := by
  unfold admissible stateOf
  constructor
  · rintro ⟨ha,h⟩
    refine ⟨ha,fun b hb => (pairGood_iff S b a).mpr ?_⟩
    intro p hp hs ht
    have hh := (extBound_iff (requested p) a.2.val l).mp (h p hp ht) b hb hs.symm
    simpa [extBound,requested,hs] using hh
  · rintro ⟨ha,h⟩
    refine ⟨ha,fun p hp ht => (extBound_iff (requested p) a.2.val l).mpr ?_⟩
    intro b hb hs
    have hh := (pairGood_iff S b a).mp (h b hb) p hp hs.symm ht
    rcases p with ⟨u,s,t⟩
    rcases b with ⟨bs,bh⟩
    change bs = s at hs
    subst s
    cases u <;> cases bs <;> simpa [extBound,requested] using hh

theorem good_cons_iff {m : ℕ} (S : Finset Pattern) (a : Choice m) (l : List (Choice m)) :
    good S (a::l) ↔ good S l ∧ admissible (stateOf S l) a := by
  rw [good,admissible_iff]

end SignedExtrema
