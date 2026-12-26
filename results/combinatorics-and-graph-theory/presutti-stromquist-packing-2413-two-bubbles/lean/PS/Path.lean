import PS.Words

/-! Read the left half from the outside in. The signature stores the masses
and the weights of BT, BTB, TBT and BTBT, in that order. -/
noncomputable section
namespace PS
open Cloud

structure Sig where
  b : ℝ
  t : ℝ
  q : ℝ
  v : ℝ
  z : ℝ
  d : ℝ
  boxes : ℝ

namespace Sig

def start : Sig := ⟨0,0,0,0,0,0,0⟩
def up (s : Sig) (w : ℝ) : Sig :=
  ⟨s.b+w, s.t, s.q, s.v+s.q*w, s.z, s.d, s.boxes+w^4⟩
def flat (s : Sig) (w : ℝ) : Sig :=
  ⟨s.b, s.t+w, s.q+s.b*w, s.v, s.z+(s.b*s.t-s.q)*w, s.d+s.v*w, s.boxes+w^4⟩
def width (s : Sig) := s.b+s.t

inductive Built : Sig → Prop
  | nil : Built start
  | up {s w} : Built s → 0 ≤ w → Built (s.up w)
  | flat {s w} : Built s → 0 ≤ w → Built (s.flat w)

structure Ready (B T : Line) (k : ℝ) : Prop where
  bs : B.Simple
  ts : T.Simple
  sep : B.Apart T
  beforeB : ∀ i, B.pos i < k
  beforeT : ∀ j, T.pos j < k
  neg : k < 0

variable {B T : Line} {k : ℝ}

lemma Ready.flip (r : Ready B T k) : Ready T B k :=
  ⟨r.ts, r.bs, fun i j => (r.sep j i).symm, r.beforeT, r.beforeB, r.neg⟩

lemma Ready.next (r : Ready B T k) (w : ℝ) (h : 0 ≤ w) :
    Ready (B.join (atom k w h)) (T.join empty) (k/2) := by
  have hk : k < k/2 := by linarith [r.neg]
  refine ⟨simple_join _ _ r.bs (fun _ _ _ => @Subsingleton.elim Unit _ _ _)
    (fun i _ => (r.beforeB i).ne),
    simple_join _ _ r.ts (fun i => i.elim) (fun _ j => j.elim), ?_, ?_, ?_, by linarith [r.neg]⟩
  · rintro (i|i) (j|j)
    · exact r.sep i j
    · exact j.elim
    · exact (r.beforeT j).ne'
    · exact j.elim
  · rintro (i|i)
    · exact (r.beforeB i).trans hk
    · exact hk
  · rintro (j|j)
    · exact (r.beforeT j).trans hk
    · exact j.elim

def Reads (s : Sig) (B T : Line) := B.mass = s.b ∧ T.mass = s.t ∧ two B T = s.q ∧
  two T B = s.b*s.t-s.q ∧ three B T B = s.v ∧ three T B T = s.z ∧ four B T B T = s.d ∧
  B.fourth+T.fourth = s.boxes

lemma Reads.up {s : Sig} {w : ℝ} (h : Reads s B T) (r : Ready B T k) (hw : 0 ≤ w) :
    Reads (s.up w) (B.join (atom k w hw)) (T.join empty) := by
  have h₁ : Before T (atom k w hw) := fun i _ => r.beforeT i
  have h₂ : Before B empty := fun _ j => j.elim
  obtain ⟨hb,ht,hq,hu,hv,hz,hd,hf⟩ := h
  simp only [Reads, Sig.up, split_four h₂ h₁ h₁ h₂ h₂ h₁, split_three h₂ h₁ h₁ h₂,
    split_three h₁ h₂ h₂ h₁, split_two h₁ h₂, split_two h₂ h₁, mass_join, mass_atom,
    mass_empty, fourth_join, fourth_atom, fourth_empty, hb,ht,hq,hu,hv,hz,hd,← hf]
  simp [two, three, four, avg_const]
  constructor <;> ring

lemma Reads.flat {s : Sig} {w : ℝ} (h : Reads s B T) (r : Ready B T k) (hw : 0 ≤ w) :
    Reads (s.flat w) (B.join empty) (T.join (atom k w hw)) := by
  have h₁ : Before B (atom k w hw) := fun i _ => r.beforeB i
  have h₂ : Before T empty := fun _ j => j.elim
  obtain ⟨hb,ht,hq,hu,hv,hz,hd,hf⟩ := h
  simp only [Reads, Sig.flat, split_four h₁ h₂ h₂ h₁ h₁ h₂, split_three h₂ h₁ h₁ h₂,
    split_three h₁ h₂ h₂ h₁, split_two h₁ h₂, split_two h₂ h₁, mass_join, mass_atom,
    mass_empty, fourth_join, fourth_atom, fourth_empty, hb,ht,hq,hu,hv,hz,hd,← hf]
  simp [two, three, four, avg_const]
  constructor <;> ring

theorem realize {s : Sig} (hs : s.Built) : ∃ B T k, Ready B T k ∧ Reads s B T := by
  induction hs with
  | nil =>
    refine ⟨empty,empty,-1,⟨fun i => i.elim,fun i => i.elim,fun i => i.elim,
      fun i => i.elim,fun i => i.elim,by norm_num⟩, ?_⟩
    simp [Reads, start, two, three, four]
  | @up s w _ hw ih =>
    obtain ⟨B,T,k,r,h⟩ := ih
    exact ⟨_,_,_,r.next w hw, h.up r hw⟩
  | @flat s w _ hw ih =>
    obtain ⟨B,T,k,r,h⟩ := ih
    exact ⟨_,_,_,(r.flip.next w hw).flip, h.flat r hw⟩

end Sig
end PS
