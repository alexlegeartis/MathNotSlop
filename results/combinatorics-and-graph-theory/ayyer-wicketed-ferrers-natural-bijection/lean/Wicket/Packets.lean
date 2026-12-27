import Wicket.Catalan

/-! The run factorization of word three, and the decorated unmatched
letters of word four. All the parsers below are total. -/
namespace Wicket

def cost (p : List Nat) := p.length + p.sum

@[simp] theorem cost_append (p q : List Nat) : cost (p ++ q) = cost p + cost q := by
  simp [cost]; omega

@[simp] theorem cost_cons (a : Nat) (p : List Nat) : cost (a :: p) = a+1+cost p := by
  simp [cost]; omega

structure Alternating where
  u : Nat
  both : List (Nat × Nat)
  w : Nat

namespace Alternating
open List

def emit (a : Alternating) : Word :=
  replicate a.u false ++
    a.both.flatMap (fun p => replicate (p.1+1) true ++ replicate (p.2+1) false) ++
    replicate a.w true

def put : Bool → Alternating → Alternating
  | false, ⟨u, l, w⟩ => ⟨u+1, l, w⟩
  | true, ⟨u+1, l, w⟩ => ⟨0, (0, u)::l, w⟩
  | true, ⟨0, [], w⟩ => ⟨0, [], w+1⟩
  | true, ⟨0, (p, q)::l, w⟩ => ⟨0, (p+1, q)::l, w⟩

def parse (v : Word) : Alternating := v.foldr put ⟨0, [], 0⟩

@[simp] theorem emit_parse (v : Word) : (parse v).emit = v := by
  induction v with
  | nil => rfl
  | cons x t ih =>
    rw [show parse (x::t) = put x (parse t) from rfl]
    suffices (put x (parse t)).emit = x :: (parse t).emit by rw [this, ih]
    generalize parse t = a
    rcases a with ⟨_|u, _|⟨⟨p, q⟩, l⟩, w⟩ <;> cases x <;>
      simp [emit, put, replicate_succ]

theorem parse_down (u : Nat) (v : Word) (l : List (Nat × Nat)) (w : Nat)
    (h : parse v = ⟨0, l, w⟩) : parse (replicate u false ++ v) = ⟨u, l, w⟩ := by
  induction u with
  | zero => exact h
  | succ u ih =>
    rw [replicate_succ, cons_append]
    change put false (parse _) = _
    rw [ih]; rfl

theorem parse_up (p q : Nat) (v : Word) (l : List (Nat × Nat)) (w : Nat)
    (h : parse v = ⟨q+1, l, w⟩) :
    parse (replicate (p+1) true ++ v) = ⟨0, (p, q)::l, w⟩ := by
  induction p with
  | zero => change put true (parse v) = _; rw [h]; rfl
  | succ p ih =>
    rw [replicate_succ, cons_append]
    change put true (parse _) = _
    rw [ih]; rfl

@[simp] theorem parse_emit (a : Alternating) : parse a.emit = a := by
  rcases a with ⟨u, l, w⟩
  unfold emit
  rw [append_assoc]
  apply parse_down
  induction l with
  | nil =>
    simp only [flatMap_nil, nil_append]
    induction w with
    | zero => rfl
    | succ w ih =>
      rw [replicate_succ]
      change put true (parse _) = _
      rw [ih]; rfl
  | cons x l ih =>
    rcases x with ⟨p, q⟩
    simp only [flatMap_cons, append_assoc]
    exact parse_up p q _ _ _ (parse_down _ _ _ _ ih)

theorem length (a : Alternating) :
    a.emit.length = a.u + a.w + cost (a.both.map Prod.fst) + cost (a.both.map Prod.snd) := by
  rcases a with ⟨u, l, w⟩
  induction l with
  | nil => simp [emit, cost]
  | cons x l ih =>
    simp only [emit, flatMap_cons, length_append, length_replicate, map_cons, cost_cons] at *
    omega

end Alternating

structure Marked where
  groups : List (Nat × Motzkin)
  tail : Nat

namespace Marked
open List

def emit (a : Marked) : List Dyck :=
  a.groups.flatMap (fun p => replicate p.1 emptyExc ++ [phi p.2]) ++ replicate a.tail emptyExc

def put : Option Motzkin → Marked → Marked
  | some e, ⟨l, v⟩ => ⟨(0, e)::l, v⟩
  | none, ⟨[], v⟩ => ⟨[], v+1⟩
  | none, ⟨(p, e)::l, v⟩ => ⟨(p+1, e)::l, v⟩

def parse (v : List Dyck) : Marked := v.foldr (fun d => put (unmark d)) ⟨[], 0⟩

theorem emit_put (o : Option Motzkin) (a : Marked) :
    (put o a).emit = decoration o :: a.emit := by
  rcases a with ⟨_|⟨⟨_, _⟩, _⟩, _⟩ <;> cases o <;> simp [emit, put, replicate_succ, decoration]

@[simp] theorem emit_parse (v : List Dyck) : (parse v).emit = v := by
  induction v with
  | nil => rfl
  | cons d t ih =>
    change (put (unmark d) (parse t)).emit = _
    rw [emit_put, decoration_unmark, ih]

theorem parse_group (p : Nat) (e : Motzkin) (t : List Dyck) (l : List (Nat × Motzkin))
    (v : Nat) (h : parse t = ⟨l, v⟩) :
    parse (replicate p emptyExc ++ phi e :: t) = ⟨(p, e)::l, v⟩ := by
  induction p with
  | zero =>
    change put (unmark (phi e)) (parse t) = _
    rw [unmark_phi, h]; rfl
  | succ p ih =>
    rw [replicate_succ, cons_append]
    change put none (parse _) = _
    rw [ih]; rfl

@[simp] theorem parse_emit (a : Marked) : parse a.emit = a := by
  rcases a with ⟨l, v⟩
  induction l with
  | nil =>
    change parse (replicate v emptyExc) = _
    induction v with
    | zero => rfl
    | succ v ih =>
      rw [replicate_succ]
      change put none (parse _) = _
      rw [ih]; rfl
  | cons x l ih =>
    rcases x with ⟨p, e⟩
    simp only [emit, flatMap_cons, append_assoc, cons_append, nil_append]
    exact parse_group p e _ _ _ ih

end Marked

variable {α : Type} [Steps α]

theorem ups_downs (l : List (Exc α)) : (ups l).length = (downs l).length := by
  induction l with
  | nil => rfl
  | cons e t ih =>
    change ((Steps.up :: e.val) ++ ups t).length = ((e.val ++ [Steps.dn]) ++ downs t).length
    simp [ih]; omega

theorem downs_append (l t : List (Exc α)) :
    (downs (l ++ t)).length = (downs l).length + (downs t).length := by
  simp [downs]

theorem downs_cons (e : Exc α) (l : List (Exc α)) :
    (downs (e :: l)).length = e.val.length + 1 + (downs l).length := by
  change ((e.val ++ [Steps.dn]) ++ downs l).length = _
  simp; omega

theorem downs_empty (n : Nat) :
    (downs (List.replicate n (emptyExc : Dyck))).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, downs_cons, ih]; simp [emptyExc, Nat.add_comm]

theorem Marked.length (a : Marked) :
    (downs a.emit).length = cost (a.groups.map Prod.fst) + a.tail +
      2*(downs (a.groups.map Prod.snd)).length := by
  rcases a with ⟨l, v⟩
  induction l with
  | nil =>
    change (downs (List.replicate v (emptyExc : Dyck))).length = 0 + v + 2*0
    rw [downs_empty]; omega
  | cons x l ih =>
    rcases x with ⟨p, e⟩
    simp only [emit, List.flatMap_cons, List.map_cons, cost_cons, downs_cons, List.append_assoc, List.cons_append,
      List.nil_append, downs_append, downs_empty, phi_length]
    simp only [emit, downs_append, downs_empty] at ih
    omega

theorem join_length (p : Parts α) :
    (join p).length = (downs p.left).length + p.center.val.length + (downs p.right).length := by
  simp [join, ups_downs, Nat.add_assoc]

end Wicket
