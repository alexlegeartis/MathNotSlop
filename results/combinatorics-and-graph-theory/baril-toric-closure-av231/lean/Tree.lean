import Basis
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
open Set
namespace Toric
noncomputable section

/-- Finite ordered binary trees; the empty constructor is the null leaf. -/
inductive Shape where
  | nil : Shape
  | node (l r : Shape) : Shape
  deriving DecidableEq

def Shape.size : Shape → ℕ
  | .nil => 0
  | .node l r => l.size+r.size+1

def Shape.height : Shape → ℕ
  | .nil => 0
  | .node l r => max l.height r.height+1

/-- Vertices of a tree, root = none, children embedded with their side. -/
def Shape.V : Shape → Type
  | .nil => Empty
  | .node l r => Option (Sum l.V r.V)

instance (s : Shape) : Fintype s.V := by
  induction s with
  | nil => exact inferInstanceAs (Fintype Empty)
  | node l r hl hr =>
    letI := hl
    letI := hr
    exact inferInstanceAs (Fintype (Option (Sum l.V r.V)))

instance (s : Shape) : DecidableEq s.V := Classical.decEq _

theorem Shape.card_V (s : Shape) : Fintype.card s.V=s.size := by
  induction s with
  | nil => rfl
  | node l r hl hr =>
    change Fintype.card (Option (Sum l.V r.V))=l.size+r.size+1
    rw [Fintype.card_option,Fintype.card_sum,hl,hr]

/-- Ranks in inorder (post=false) or postorder (post=true).
    In both orders, left precedes right. -/
def Shape.rank : (s : Shape) → Bool → s.V → ℕ
  | .nil,_,a => Empty.elim a
  | .node l r,post,a =>
    match a with
    | none => if post then l.size+r.size else l.size
    | some (.inl a) => l.rank post a
    | some (.inr a) => l.size+(if post then 0 else 1)+r.rank post a

theorem Shape.rank_lt (s : Shape) (post : Bool) (a : s.V) : s.rank post a<s.size := by
  induction s with
  | nil => exact Empty.elim a
  | node l r hl hr =>
    change Option (Sum l.V r.V) at a
    rcases a with _|a
    · cases post <;> simp [Shape.rank,Shape.size] <;> omega
    · rcases a with a|a
      · have hh := hl a
        simp [Shape.rank,Shape.size]
        omega
      · have hh := hr a
        cases post <;> simp [Shape.rank,Shape.size] <;> omega

theorem Shape.rank_inj (s : Shape) (post : Bool) : Function.Injective (s.rank post) := by
  induction s with
  | nil => intro a; exact Empty.elim a
  | node l r hl hr =>
    intro a b h
    change Option (Sum l.V r.V) at a b
    have h' : (Shape.node l r).rank post a=(Shape.node l r).rank post b := h
    change a=b
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        cases b with
        | inl b =>
          have hb := l.rank_lt post b
          cases post <;> simp [Shape.rank] at h' <;> omega
        | inr b =>
          have hb := r.rank_lt post b
          cases post <;> simp [Shape.rank] at h' <;> omega
    | some a =>
      cases b with
      | none =>
        cases a with
        | inl a =>
          have ha := l.rank_lt post a
          cases post <;> simp [Shape.rank] at h' <;> omega
        | inr a =>
          have ha := r.rank_lt post a
          cases post <;> simp [Shape.rank] at h' <;> omega
      | some b =>
        cases a with
        | inl a =>
          cases b with
          | inl b =>
            simp only [Shape.rank] at h'
            rw [hl h']
          | inr b =>
            have ha := l.rank_lt post a
            cases post <;> simp [Shape.rank] at h' <;> omega
        | inr a =>
          cases b with
          | inl b =>
            have hb := l.rank_lt post b
            cases post <;> simp [Shape.rank] at h' <;> omega
          | inr b =>
            apply congrArg (fun c : r.V => some (Sum.inr c))
            apply hr
            simp only [Shape.rank] at h'
            omega

def natOrder : SO ℕ := ⟨(· < ·),lt_irrefl,lt_trans,fun h => lt_or_gt_of_ne h⟩

def treeOrders (s : Shape) : Two s.V :=
  ⟨natOrder.pull (s.rank false) (s.rank_inj false),natOrder.pull (s.rank true) (s.rank_inj true)⟩

/-- Classical bijection between ordered binary trees labeled by postorder and
    231-avoiders read inorder. Defant--Kravitz--Sah, arXiv:1908.03197, Prop. 2.4
    (the ordinary stack-sortable bijection, not the new toric assertion). -/
def Tree231Input : Prop :=
  (∀ s : Shape, Avoid231 (treeOrders s)) ∧
  ∀ P : Perm, Avoid231 P.2 → ∃ s : Shape, ∃ e : s.V ≃ Fin P.1, Emb (treeOrders s) P.2 e

/-- An actual finite ranked marked tree: nil is nullary, every genuine node has two
    (possibly null) children and a finite-alphabet decoration. -/
structure Tree (L : Type) where
  shape : Shape
  lab : shape.V → L

def Tree.nil {L : Type} : Tree L := ⟨.nil,Empty.elim⟩

def Tree.node {L : Type} (a : L) (l r : Tree L) : Tree L :=
  ⟨.node l.shape r.shape,fun v => match v with
    | none => a
    | some (.inl x) => l.lab x
    | some (.inr x) => r.lab x⟩

def Tree.size {L : Type} (t : Tree L) : ℕ := t.shape.size
def Tree.height {L : Type} (t : Tree L) : ℕ := t.shape.height

theorem Tree.node_size {L : Type} (a : L) (l r : Tree L) :
    (Tree.node a l r).size=l.size+r.size+1 := rfl
theorem Tree.node_height {L : Type} (a : L) (l r : Tree L) :
    (Tree.node a l r).height=max l.height r.height+1 := rfl

theorem Tree.nil_size {L : Type} : (Tree.nil : Tree L).size=0 := rfl
theorem Tree.nil_height {L : Type} : (Tree.nil : Tree L).height=0 := rfl

@[elab_as_elim] theorem Tree.ind {L : Type} {P : Tree L → Prop}
    (hn : P Tree.nil) (hi : ∀ a l r, P l → P r → P (Tree.node a l r)) :
    ∀ t : Tree L, P t := by
  rintro ⟨s,f⟩
  induction s with
  | nil =>
    have he : f=Empty.elim := by funext a; exact Empty.elim a
    simpa [he,Tree.nil] using hn
  | node l r hl hr =>
    let lt : Tree L := ⟨l,fun x => f (some (.inl x))⟩
    let rt : Tree L := ⟨r,fun x => f (some (.inr x))⟩
    have hh := hi (f none) lt rt (hl _) (hr _)
    have he : Tree.node (f none) lt rt=⟨Shape.node l r,f⟩ := by
      unfold Tree.node lt rt
      congr
      funext a
      cases a with
      | none => rfl
      | some a => cases a <;> rfl
    rwa [he] at hh

theorem Tree.height_le_size {L : Type} (t : Tree L) : t.height≤t.size := by
  induction t using Tree.ind with
  | hn => rfl
  | hi a l r hl hr =>
    rw [Tree.node_size,Tree.node_height]
    omega

end
end Toric
