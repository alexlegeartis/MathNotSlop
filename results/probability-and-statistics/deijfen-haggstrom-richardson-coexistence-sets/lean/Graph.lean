module
public import Base
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section
open Finset Set
namespace DH

abbrev Terminal := {p : ℕ×ℕ // p.2≤active p.1}
def term (n i : ℕ) (hi : i≤active n) : Terminal := ⟨(n,i),hi⟩
def mainTerm (n : ℕ) : Terminal := term n 0 (Nat.zero_le _)

inductive Segment where
  | vertical (n i : ℕ) (hi : i≤active (n+1))
  | bridge (r : ℕ)
  deriving DecidableEq

def parentIndex (n i : ℕ) : ℕ := if i≤active n then i else 0
theorem parentIndex_le (n i : ℕ) : parentIndex n i≤active n := by
  unfold parentIndex
  split_ifs <;> omega
def Segment.start : Segment→Terminal
  | .vertical n i _ => term n (parentIndex n i) (parentIndex_le n i)
  | .bridge r => mainTerm (3*r+2)
def Segment.stop : Segment→Terminal
  | .vertical n i hi => term (n+1) i hi
  | .bridge r => term (3*r+2) (testSide r) (testSide_le r)
def Segment.stage : Segment→ℕ
  | .vertical n _ _ => n
  | .bridge r => 3*r+1

theorem segment_distinct (s : Segment) : s.start≠s.stop := by
  cases s with
  | vertical n i hi =>
    intro h
    have hh := congrArg (fun q : Terminal=>q.val.1) h
    simp [Segment.start,Segment.stop,term] at hh
  | bridge r =>
    intro h
    have hh := congrArg (fun q : Terminal=>q.val.2) h
    simp [Segment.start,Segment.stop,mainTerm,term] at hh
    exact (Nat.ne_of_gt (testSide_pos r)) hh.symm

def Segment.code : Segment→Bool×ℕ×ℕ
  | .vertical n i _ => (false,n,i)
  | .bridge r => (true,r,0)
theorem segment_code_injective : Function.Injective Segment.code := by
  intro s t h
  cases s <;> cases t <;> simp [Segment.code] at h <;> simp_all
instance : Countable Segment := (Function.Embedding.mk _ segment_code_injective).countable

abbrev Interior (L : Segment→ℕ) := {p : Segment×ℕ // 0<p.2 ∧ p.2<L p.1}
abbrev Vertex (L : Segment→ℕ) := Terminal ⊕ Interior L
abbrev Edge (L : Segment→ℕ) := Σ s : Segment, Fin (L s)
def point (L : Segment→ℕ) (s : Segment) (k : ℕ) (hk : k≤L s) : Vertex L :=
  if h : k=0 then .inl s.start
  else if h' : k=L s then .inl s.stop
  else .inr ⟨(s,k),by change 0<k ∧ k<L s; omega⟩

theorem point_congr (L : Segment→ℕ) (s : Segment) {j k : ℕ} (hj : j≤L s) (hk : k≤L s) (h : j=k) :
    point L s j hj=point L s k hk := by subst k; rfl

@[simp] theorem point_zero (L : Segment→ℕ) (s : Segment) :
    point L s 0 (Nat.zero_le _)=.inl s.start := by simp [point]
@[simp] theorem point_last (L : Segment→ℕ) (hL : ∀ s,2≤L s) (s : Segment) :
    point L s (L s) le_rfl=.inl s.stop := by
  simp [point,show L s≠0 by have := hL s; omega]
theorem point_inner (L : Segment→ℕ) (s : Segment) {k : ℕ} (h0 : 0<k) (hk : k<L s) :
    point L s k hk.le=.inr ⟨(s,k),⟨h0,hk⟩⟩ := by
  simp [point,show k≠0 by omega,show k≠L s by omega]
theorem point_inner_inv {L : Segment→ℕ} {s : Segment} {k : ℕ} {hk : k≤L s}
    {p : Interior L} (h : point L s k hk=.inr p) : p.val=(s,k) := by
  unfold point at h
  split_ifs at h <;> simp_all
  exact congrArg Subtype.val h.symm

def lo {L : Segment→ℕ} (e : Edge L) : Vertex L := point L e.1 e.2.val e.2.isLt.le
def hi {L : Segment→ℕ} (e : Edge L) : Vertex L := point L e.1 (e.2.val+1) e.2.isLt

def Incident {L : Segment→ℕ} (e : Edge L) (u v : Vertex L) : Prop :=
  (lo e=u ∧ hi e=v) ∨ (lo e=v ∧ hi e=u)

def Adj {L : Segment→ℕ} (u v : Vertex L) : Prop := ∃ e : Edge L,Incident e u v

theorem incident_symm {L : Segment→ℕ} {e : Edge L} {u v : Vertex L}
    (h : Incident e u v) : Incident e v u := h.symm
theorem adj_symm {L : Segment→ℕ} {u v : Vertex L} (h : Adj u v) : Adj v u := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,incident_symm he⟩

theorem edge_ne {L : Segment→ℕ} (hL : ∀ s,2≤L s) (e : Edge L) : lo e≠hi e := by
  rcases e with ⟨s,k⟩
  intro he
  by_cases hk : k.val=0
  · have hh : k.val+1<L s := by have := hL s; omega
    unfold lo hi at he
    rw [point_inner _ _ (by omega) hh] at he
    simp [point,hk] at he
  · have h0 : 0<k.val := by omega
    unfold lo hi at he
    rw [point_inner _ _ h0 k.isLt] at he
    have hv := point_inner_inv he.symm
    simp at hv
theorem adj_irrefl {L : Segment→ℕ} (hL : ∀ s,2≤L s) (v : Vertex L) : ¬Adj v v := by
  rintro ⟨e,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩ <;> exact edge_ne hL e (h₁.trans h₂.symm)

def Vertex.level {L : Segment→ℕ} : Vertex L→ℕ
  | .inl t => t.val.1
  | .inr p => p.val.1.stage+1

theorem point_level {L : Segment→ℕ} (s : Segment) (k : ℕ) (hk : k≤L s) :
    s.stage≤(point L s k hk).level ∧ (point L s k hk).level≤s.stage+1 := by
  unfold point
  split_ifs <;> cases s <;> simp [Vertex.level,Segment.start,Segment.stop,Segment.stage,term,mainTerm] <;> omega

theorem terminal_point {L : Segment→ℕ} {s : Segment} {k : ℕ} {hk : k≤L s}
    {t : Terminal} (h : point L s k hk=.inl t) :
    (k=0 ∧ s.start=t) ∨ (k=L s ∧ s.stop=t) := by
  unfold point at h
  split_ifs at h <;> simp_all

theorem inner_incident {L : Segment→ℕ} {s : Segment} {k : ℕ}
    (h0 : 0<k) (hk : k<L s) {e : Edge L} {v : Vertex L}
    (h : Incident e (.inr ⟨(s,k),⟨h0,hk⟩⟩) v) :
    (∃ hlt : k-1<L s, e=⟨s,⟨k-1,hlt⟩⟩ ∧ v=point L s (k-1) hlt.le) ∨
    (e=⟨s,⟨k,hk⟩⟩ ∧ v=point L s (k+1) hk) := by
  rcases e with ⟨r,j⟩
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have hp := point_inner_inv h₁
    simp only [Prod.mk.injEq] at hp
    obtain ⟨he,hj⟩ := hp
    subst r
    have heq : j=⟨k,hk⟩ := Fin.ext hj.symm
    subst j
    exact Or.inr ⟨rfl,h₂.symm⟩
  · have hp := point_inner_inv h₂
    simp only [Prod.mk.injEq] at hp
    obtain ⟨he,hj⟩ := hp
    subst r
    have hlt : k-1<L s := by omega
    have heq : j=⟨k-1,hlt⟩ := Fin.ext (by change j.val=k-1; omega)
    subst j
    exact Or.inl ⟨hlt,rfl,h₁.symm⟩

/-- A terminal incidence is precisely an entry at one end of the segment. -/
theorem terminal_incident {L : Segment→ℕ} (hL : ∀ s,2≤L s)
    {t : Terminal} {e : Edge L} {v : Vertex L} (h : Incident e (.inl t) v) :
    (e.2.val=0 ∧ e.1.start=t ∧ v=point L e.1 1 (by have := hL e.1; omega)) ∨
    (e.2.val+1=L e.1 ∧ e.1.stop=t ∧ v=point L e.1 (L e.1-1) (Nat.sub_le _ _)) := by
  obtain ⟨s,k⟩ := e
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rcases terminal_point h₁ with ⟨hk,ht⟩|⟨hk,ht⟩
    · left
      refine ⟨hk,ht,?_⟩
      change point L s (k.val+1) k.isLt=v at h₂
      have hEq : k.val+1=1 := by change k.val=0 at hk; omega
      exact h₂.symm.trans (point_congr L s _ _ hEq)
    · have hlt := k.isLt
      omega
  · rcases terminal_point h₂ with ⟨hk,ht⟩|⟨hk,ht⟩
    · omega
    · right
      refine ⟨hk,ht,?_⟩
      change point L s k.val k.isLt.le=v at h₁
      have hEq : k.val=L s-1 := by
        change k.val+1=L s at hk
        omega
      exact h₁.symm.trans (point_congr L s _ _ hEq)

#print axioms DH.edge_ne
#print axioms DH.inner_incident
#print axioms DH.terminal_incident
end DH
