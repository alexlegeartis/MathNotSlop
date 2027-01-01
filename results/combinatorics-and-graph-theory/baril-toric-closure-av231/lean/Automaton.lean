import Sentence
open Set
namespace Toric
noncomputable section

/-- Deterministic bottom-up automaton for the finite ranked alphabet with one
    nullary null-leaf and one rank-two symbol for each element of L. -/
structure Automaton (L : Type) where
  states : ℕ
  nilState : Fin states
  step : L → Fin states → Fin states → Fin states
  accept : Fin states → Bool

def Automaton.evalShape {L : Type} (A : Automaton L) :
    (s : Shape) → (s.V → L) → Fin A.states
  | .nil,_ => A.nilState
  | .node l r,f => A.step (f none) (A.evalShape l (fun a => f (some (.inl a))))
      (A.evalShape r (fun a => f (some (.inr a))))

def Automaton.run {L : Type} (A : Automaton L) (t : Tree L) : Fin A.states :=
  A.evalShape t.shape t.lab
def Automaton.accepts {L : Type} (A : Automaton L) (t : Tree L) : Prop :=
  A.accept (A.run t)=true

theorem Automaton.run_nil {L : Type} (A : Automaton L) : A.run Tree.nil=A.nilState := rfl
theorem Automaton.run_node {L : Type} (A : Automaton L) (a : L) (l r : Tree L) :
    A.run (Tree.node a l r)=A.step a (A.run l) (A.run r) := rfl

/-- Generic effective finite-tree MSO-to-deterministic-automaton theorem, applied
    to the fixed FO vocabulary with inorder/postorder (MSO-definable by child
    relations), flag predicates, equality, and a single added fixed root.
    Arbitrary FO formulas, with any free variables fixed at the added root.
    Thatcher--Wright (1968), Doner (1970); Thomas, Languages, Automata and
    Logic, Theorem 3.8 (finite-tree version and determinization).
    This is not a premise about the toric language or any specific formula. -/
structure CompilerInput where
  compile : FO → Automaton Flags
  correct : ∀ (φ : FO) (t : Tree Flags),
    (compile φ).accepts t ↔ φ.eval t (fun _ => none)

theorem compile_basis (compiler : CompilerInput) (t : Tree Flags) :
    (compiler.compile basisF).accepts t ↔ BasisCode t :=
  (compiler.correct basisF t).trans (eval_basisF t _)

/-- A finite binary tree with one distinguished hole. -/
inductive Context (L : Type) where
  | hole
  | left (a : L) (c : Context L) (r : Tree L)
  | right (a : L) (l : Tree L) (c : Context L)
  deriving Inhabited

def Context.fill {L : Type} : Context L → Tree L → Tree L
  | .hole,t => t
  | .left a c r,t => Tree.node a (c.fill t) r
  | .right a l c,t => Tree.node a l (c.fill t)

def Context.mass {L : Type} : Context L → ℕ
  | .hole => 0
  | .left _ c r => c.mass+r.size+1
  | .right _ l c => l.size+c.mass+1

def Context.comp {L : Type} : Context L → Context L → Context L
  | .hole,d => d
  | .left a c r,d => .left a (c.comp d) r
  | .right a l c,d => .right a l (c.comp d)

theorem Context.fill_comp {L : Type} (c d : Context L) (t : Tree L) :
    (c.comp d).fill t=c.fill (d.fill t) := by
  induction c with
  | hole => rfl
  | left a c r ih => simp [Context.comp,Context.fill,ih]
  | right a l c ih => simp [Context.comp,Context.fill,ih]

theorem Context.fill_size {L : Type} (c : Context L) (t : Tree L) :
    (c.fill t).size=c.mass+t.size := by
  induction c with
  | hole => simp [Context.fill,Context.mass]
  | left a c r ih =>
    rw [show (Context.left a c r).fill t=Tree.node a (c.fill t) r by rfl,Tree.node_size,ih]
    simp [Context.mass]; omega
  | right a l c ih =>
    rw [show (Context.right a l c).fill t=Tree.node a l (c.fill t) by rfl,Tree.node_size,ih]
    simp [Context.mass]; omega

theorem Context.state_fill {L : Type} (A : Automaton L) (c : Context L) {t u : Tree L}
    (h : A.run t=A.run u) : A.run (c.fill t)=A.run (c.fill u) := by
  induction c with
  | hole => exact h
  | left a c r ih => simp [Context.fill,Automaton.run_node,ih]
  | right a l c ih => simp [Context.fill,Automaton.run_node,ih]

def Context.iter {L : Type} (c : Context L) (t : Tree L) : ℕ → Tree L
  | 0 => t
  | n+1 => c.fill (c.iter t n)

theorem Context.iter_size {L : Type} (c : Context L) (t : Tree L) (n : ℕ) :
    (c.iter t n).size=n*c.mass+t.size := by
  induction n with
  | zero => simp [Context.iter]
  | succ n ih =>
    rw [Context.iter,Context.fill_size,ih,Nat.succ_mul]
    omega

theorem Context.iter_state {L : Type} (A : Automaton L) (c : Context L) (t : Tree L)
    (h : A.run (c.fill t)=A.run t) (n : ℕ) : A.run (c.iter t n)=A.run t := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Context.state_fill A c ih).trans h

/-- An accepted language with a common bound on tree sizes cannot have a
    repeat of a state between a subtree and a strict descendant. -/
def NoRepeat {L : Type} (A : Automaton L) (t : Tree L) : Prop :=
  ∀ c d : Context L, ∀ u : Tree L, t=c.fill (d.fill u) → 0<d.mass →
    A.run (d.fill u)≠A.run u

theorem no_repeat_of_bounded {L : Type} (A : Automaton L)
    (k : ℕ) (hk : ∀ t, A.accepts t → t.size≤k) {t : Tree L} (ht : A.accepts t) :
    NoRepeat A t := by
  intro c d u he hp hrep
  let v := c.fill (d.iter u (k+1))
  have hs : A.run v=A.run t := by
    rw [he]
    exact Context.state_fill A c ((Context.iter_state A d u hrep _).trans hrep.symm)
  have hv : A.accepts v := by
    unfold Automaton.accepts at *
    rwa [hs]
  have hb := hk v hv
  change (c.fill (d.iter u (k+1))).size≤k at hb
  rw [Context.fill_size,Context.iter_size] at hb
  have hh : k+1≤(k+1)*d.mass := by
    simpa using Nat.mul_le_mul_left (k+1) hp
  omega

theorem no_repeat_left {L : Type} (A : Automaton L) (a : L) (l r : Tree L)
    (h : NoRepeat A (Tree.node a l r)) : NoRepeat A l := by
  intro c d u he hp hr
  apply h (.left a c r) d u
  · change Tree.node a l r=Tree.node a (c.fill (d.fill u)) r
    rw [← he]
  · exact hp
  · exact hr

theorem no_repeat_right {L : Type} (A : Automaton L) (a : L) (l r : Tree L)
    (h : NoRepeat A (Tree.node a l r)) : NoRepeat A r := by
  intro c d u he hp hr
  apply h (.right a l c) d u
  · change Tree.node a l r=Tree.node a l (c.fill (d.fill u))
    rw [← he]
  · exact hp
  · exact hr

/-- On a longest branch (including the terminal null), all states are distinct
    if no repeat is possible. The finite set also remembers its subtree witnesses. -/
theorem path_states {L : Type} (A : Automaton L) (t : Tree L) (ht : NoRepeat A t) :
    ∃ S : Finset (Fin A.states), S.card=t.height+1 ∧
      ∀ q∈S, ∃ c : Context L, ∃ u : Tree L, t=c.fill u ∧ A.run u=q := by
  classical
  induction t using Tree.ind with
  | hn =>
    refine ⟨{A.run Tree.nil},by simp [Tree.nil_height],?_⟩
    intro q hq
    refine ⟨.hole,Tree.nil,rfl,?_⟩
    have hq' : q=A.run Tree.nil := by simpa using hq
    exact hq'.symm
  | hi a l r hl hr =>
    by_cases h : l.height≤r.height
    · obtain ⟨S,hs,hS⟩ := hr (no_repeat_right A a l r ht)
      have hn : A.run (Tree.node a l r)∉S := by
        intro hmem
        obtain ⟨c,u,he,hq⟩ := hS _ hmem
        apply ht Context.hole (.right a l c) u
        · change Tree.node a l r=Tree.node a l (c.fill u)
          rw [← he]
        · simp [Context.mass]
        · change A.run (Tree.node a l (c.fill u))=A.run u
          rw [← he,hq]
      refine ⟨insert (A.run (Tree.node a l r)) S,?_,?_⟩
      · rw [Finset.card_insert_of_notMem hn,hs,Tree.node_height,max_eq_right h]
      · intro q hq
        rcases Finset.mem_insert.mp hq with hq|hq
        · exact ⟨.hole,_,rfl,hq.symm⟩
        · obtain ⟨c,u,he,hu⟩ := hS _ hq
          exact ⟨.right a l c,u,by change Tree.node a l r=Tree.node a l (c.fill u); rw [← he],hu⟩
    · obtain ⟨S,hs,hS⟩ := hl (no_repeat_left A a l r ht)
      have hn : A.run (Tree.node a l r)∉S := by
        intro hmem
        obtain ⟨c,u,he,hq⟩ := hS _ hmem
        apply ht Context.hole (.left a c r) u
        · change Tree.node a l r=Tree.node a (c.fill u) r
          rw [← he]
        · simp [Context.mass]
        · change A.run (Tree.node a (c.fill u) r)=A.run u
          rw [← he,hq]
      refine ⟨insert (A.run (Tree.node a l r)) S,?_,?_⟩
      · rw [Finset.card_insert_of_notMem hn,hs,Tree.node_height,max_eq_left (le_of_not_ge h)]
      · intro q hq
        rcases Finset.mem_insert.mp hq with hq|hq
        · exact ⟨.hole,_,rfl,hq.symm⟩
        · obtain ⟨c,u,he,hu⟩ := hS _ hq
          exact ⟨.left a c r,u,by change Tree.node a l r=Tree.node a (c.fill u) r; rw [← he],hu⟩

theorem accepted_height_bound {L : Type} (A : Automaton L) (k : ℕ)
    (hk : ∀ t, A.accepts t → t.size≤k) {t : Tree L} (ht : A.accepts t) :
    t.height+1≤A.states := by
  obtain ⟨S,hs,hS⟩ := path_states A t (no_repeat_of_bounded A k hk ht)
  rw [← hs]
  simpa using Finset.card_le_univ S

end
end Toric
