import PS.Path
import PS.Count

/-! Combine the three types. The polynomial below is chosen so that its
increments are exact line integrals along a horizontal or rising step. -/
noncomputable section
namespace PS
open Cloud Finset
namespace Sig

def area (s : Sig) := s.b^2/2 + s.q

def cost (s : Sig) :=
  let b := s.b
  let t := s.t
  let q := s.q
  (-4)*s.area + (-4*b^3/3 + 4*b^2*t - 8*b*q + 4*q*t + 8*s.v + 4*s.z) +
    (b^4/3 + 4*b^3*t/3 + 4*b*q*t + 4*s.d - 2*q^2 - 4*t*s.v)

def value (s : Sig) := 1 + 8*s.area^2 + s.cost

variable {B T : Line} {k : ℝ}

lemma Ready.reflect_before (r : Ready B T k) : Before B (reflect T) := by
  intro i j
  change B.pos i < -T.pos j
  linarith [r.beforeB i, r.beforeT j, r.neg]

lemma Ready.self_before (r : Ready B T k) : Before B (reflect B) := by
  intro i j
  change B.pos i < -B.pos j
  linarith [r.beforeB i, r.beforeB j, r.neg]

lemma Ready.simple (r : Ready B T k) : (B.join (reflect T)).Simple :=
  simple_join _ _ r.bs (simple_map _ _ r.ts neg_injective)
    (fun i j => (r.reflect_before i j).ne)

lemma Ready.apart (r : Ready B T k) :
    (B.join (reflect T)).Apart (T.join (reflect B)) := by
  rintro (i|i) (j|j)
  · exact r.sep i j
  · exact (r.self_before i j).ne
  · exact (r.flip.self_before j i).ne'
  · intro he
    change -T.pos i = -B.pos j at he
    exact r.sep j i (neg_injective he.symm)

def Draw (s : Sig) (L : Cloud Pt) : Prop :=
  ∃ B T k, Ready B T k ∧ Reads s B T ∧
    L = layout (B.join (reflect T)) (T.join (reflect B))

theorem draw {s : Sig} (hs : s.Built) : ∃ L, Draw s L := by
  obtain ⟨B,T,k,r,h⟩ := realize hs
  exact ⟨_,B,T,k,r,h,rfl⟩

/-- A finite four-segment plot with the indicated background and box weights.
Its four individual segment masses are one, before normalization. -/
theorem Draw.plot {s : Sig} {L : Cloud Pt} (hs : Draw s L) (hw : s.width = 1) :
    Function.Injective (Prod.fst ∘ L.pos) ∧
      Function.Injective (Prod.snd ∘ L.pos) ∧ L.mass = 4 ∧ L.fourth = 4*s.boxes ∧
      count L = s.value := by
  obtain ⟨B,T,k,r,h,rfl⟩ := hs
  obtain ⟨hb,ht,hq,hu,hv,hz,hd,hf⟩ := h
  have h₁ := r.self_before
  have h₂ := r.flip.self_before
  have ⟨hx,hy⟩ := simple_layout _ _ r.simple r.flip.simple r.apart
  refine ⟨hx, hy, ?_, ?_, ?_⟩
  · simp [layout, hb, ht]; unfold width at hw; linarith
  · simp [layout]; linarith
  rw [count_layout, split_two h₂ h₁, split_three h₁ h₂ h₂ h₁, split_three h₂ h₁ h₁ h₂,
    split_four h₁ h₂ h₂ h₁ h₁ h₂]
  simp only [reflect_two, reflect_three, reflect_four, mass_join, reflect_mass,
    hb,ht,hq,hu,hv,hz,hd]
  have hh : s.t = 1 - s.b := by unfold width at hw; linarith
  unfold value cost area
  rw [hh]
  ring

end Sig
end PS
