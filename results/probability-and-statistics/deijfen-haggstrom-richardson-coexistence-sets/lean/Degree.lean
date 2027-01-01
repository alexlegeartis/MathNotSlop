module
public import GraphFinite
@[expose] public section
open Finset Set
namespace DH

def firstEdge {L : Segment→ℕ} (hL : ∀ s,2≤L s) (s : Segment) : Edge L :=
  ⟨s,⟨0,by have := hL s; omega⟩⟩
def lastEdge {L : Segment→ℕ} (hL : ∀ s,2≤L s) (s : Segment) : Edge L :=
  ⟨s,⟨L s-1,by have := hL s; omega⟩⟩
def nextSeg (t : Terminal) : Segment :=
  .vertical t.val.1 t.val.2 (t.property.trans (active_mono (Nat.le_succ _)))
def prevSeg (t : Terminal) : Segment :=
  if h : 0<t.val.1 then .vertical (t.val.1-1) t.val.2 (by simpa [show t.val.1-1+1=t.val.1 by omega] using t.property)
  else nextSeg t

def extraEdge {L : Segment→ℕ} (hL : ∀ s,2≤L s) (t : Terminal) : Edge L :=
  if t.val.1%3=0 then firstEdge hL (.vertical t.val.1 (active (t.val.1+1)) le_rfl)
  else if t.val.1%3=2 then
    if t.val.2=0 then firstEdge hL (.bridge (t.val.1/3))
    else lastEdge hL (.bridge (t.val.1/3))
  else firstEdge hL (nextSeg t)

noncomputable def terminalEdges {L : Segment→ℕ} (hL : ∀ s,2≤L s) (t : Terminal) : Finset (Edge L) := by
  classical
  exact {firstEdge hL (nextSeg t),lastEdge hL (prevSeg t),extraEdge hL t}

theorem incoming_vertical {L : Segment→ℕ} (hL : ∀ s,2≤L s)
    (n i : ℕ) (h : i≤active (n+1)) :
    prevSeg (Segment.stop (.vertical n i h))=.vertical n i h := by
  simp [prevSeg,Segment.stop,term]

theorem outgoing_vertical (n i : ℕ) (h : i≤active (n+1))
    (hOld : i≤active n) : nextSeg (Segment.start (.vertical n i h))=.vertical n i h := by
  simp [nextSeg,Segment.start,term,parentIndex,hOld]
theorem outgoing_birth {L : Segment→ℕ} (hL : ∀ s,2≤L s) 
    (n i : ℕ) (h : i≤active (n+1)) (hnew : ¬i≤active n) :
    extraEdge hL (Segment.start (.vertical n i h))=
      firstEdge hL (.vertical n i h) := by
  have hn : n%3=0 := by
    have hh := active_succ n
    by_contra hn
    simp [hn] at hh
    omega
  have hi : i=active (n+1) := by
    have hh := active_succ n
    simp [hn] at hh
    omega
  subst i
  simp [extraEdge,Segment.start,term,parentIndex,hnew,hn]

theorem bridge_start_extra {L : Segment→ℕ} (hL : ∀ s,2≤L s) (r : ℕ) :
    extraEdge hL (Segment.start (.bridge r))=firstEdge hL (.bridge r) := by
  have hmod : (3*r+2)%3=2 := by omega
  have hdiv : (3*r+2)/3=r := by omega
  simp [extraEdge,Segment.start,mainTerm,term,hmod,hdiv]
theorem bridge_stop_extra {L : Segment→ℕ} (hL : ∀ s,2≤L s) (r : ℕ) :
    extraEdge hL (Segment.stop (.bridge r))=lastEdge hL (.bridge r) := by
  have hmod : (3*r+2)%3=2 := by omega
  have hdiv : (3*r+2)/3=r := by omega
  simp [extraEdge,Segment.stop,term,hmod,hdiv,ne_of_gt (testSide_pos r)]

theorem incident_terminal_cover {L : Segment→ℕ} (hL : ∀ s,2≤L s)
    {t : Terminal} {e : Edge L} {v : Vertex L} (h : Incident e (.inl t) v) :
    e∈terminalEdges hL t := by
  classical
  rcases e with ⟨s,k⟩
  rcases terminal_incident hL h with ⟨hk,ht,_⟩|⟨hk,ht,_⟩
  · have he : (⟨s,k⟩ : Edge L)=firstEdge hL s := by
      congr
      exact Fin.ext hk
    subst t
    rw [he]
    change firstEdge hL s∈terminalEdges hL s.start
    unfold terminalEdges
    cases s with
    | vertical n i hi =>
      by_cases hOld : i≤active n
      · exact Finset.mem_insert.mpr (Or.inl (congrArg (firstEdge hL) (outgoing_vertical n i hi hOld).symm))
      · apply Finset.mem_insert.mpr; right
        apply Finset.mem_insert.mpr; right
        rw [Finset.mem_singleton]
        exact (outgoing_birth hL n i hi hOld).symm
    | bridge r =>
      apply Finset.mem_insert.mpr; right
      apply Finset.mem_insert.mpr; right
      rw [Finset.mem_singleton]
      exact (bridge_start_extra hL r).symm
  · have he : (⟨s,k⟩ : Edge L)=lastEdge hL s := by
      congr
      apply Fin.ext
      change k.val+1=L s at hk
      change k.val=L s-1
      omega
    subst t
    rw [he]
    change lastEdge hL s∈terminalEdges hL s.stop
    unfold terminalEdges
    cases s with
    | vertical n i hi =>
      apply Finset.mem_insert.mpr; right
      apply Finset.mem_insert.mpr; left
      exact congrArg (lastEdge hL) (incoming_vertical hL n i hi).symm
    | bridge r =>
      apply Finset.mem_insert.mpr; right
      apply Finset.mem_insert.mpr; right
      rw [Finset.mem_singleton]
      exact (bridge_stop_extra hL r).symm

noncomputable def incidentCover {L : Segment→ℕ} (hL : ∀ s,2≤L s) :
    Vertex L→Finset (Edge L)
  | .inl t => terminalEdges hL t
  | .inr p => by
    classical
    exact {⟨p.val.1,⟨p.val.2-1,by have := p.property.2; omega⟩⟩,
      ⟨p.val.1,⟨p.val.2,p.property.2⟩⟩}

theorem incident_cover {L : Segment→ℕ} (hL : ∀ s,2≤L s)
    {u v : Vertex L} {e : Edge L} (h : Incident e u v) : e∈incidentCover hL u := by
  classical
  cases u with
  | inl t => exact incident_terminal_cover hL h
  | inr p =>
    rcases inner_incident p.property.1 p.property.2 h with ⟨hlt,he,_⟩|⟨he,_⟩
    · simp [incidentCover,he]
    · simp [incidentCover,he]

theorem cover_card {L : Segment→ℕ} (hL : ∀ s,2≤L s) (u : Vertex L) :
    (incidentCover hL u).card≤3 := by
  classical
  cases u with
  | inl t =>
    unfold incidentCover terminalEdges
    exact (card_insert_le _ _).trans (by have := card_insert_le (lastEdge hL (prevSeg t)) {extraEdge hL t}; simp at this; omega)
  | inr p =>
    simp only [incidentCover]
    have := card_insert_le (α:=Edge L) ⟨p.val.1,⟨p.val.2-1,by have := p.property.2; omega⟩⟩
      {⟨p.val.1,⟨p.val.2,p.property.2⟩⟩}
    simp at this
    omega

noncomputable def neighbors {L : Segment→ℕ} (hL : ∀ s,2≤L s) (u : Vertex L) : Finset (Vertex L) := by
  classical
  exact (incidentCover hL u).image fun e=>if lo e=u then hi e else lo e

theorem adj_neighbor {L : Segment→ℕ} (hL : ∀ s,2≤L s) {u v : Vertex L}
    (h : Adj u v) : v∈neighbors hL u := by
  classical
  obtain ⟨e,he⟩ := h
  unfold neighbors
  refine Finset.mem_image.mpr ⟨e,incident_cover hL he,?_⟩
  rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · simp [h₁,h₂]
  · have hn : lo e≠u := by rw [←h₂]; exact edge_ne hL e
    rw [if_neg hn,h₁]

theorem neighbors_card {L : Segment→ℕ} (hL : ∀ s,2≤L s) (u : Vertex L) :
    (neighbors hL u).card≤3 := card_image_le.trans (cover_card hL u)

#print axioms DH.incident_cover
#print axioms DH.neighbors_card
end DH
