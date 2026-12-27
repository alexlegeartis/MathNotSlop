import Wicket.Align

/-!
Ayyer's question (J. Integer Sequences 10 (2007), §5, equation (20) and
footnote 2). One ordered quadruple of nonempty Ferrers diagrams and one
ordinary Dyck word. Both functions are executable on row lists.
-/
namespace Wicket

abbrev Target := Ferrers × Ferrers × Ferrers × Ferrers × Dyck

def weight : Target → Nat
  | (a, b, c, d, t) => a.half + b.half + c.half + d.half + t.val.length

def enclose (w : Words) : Target :=
  (diagram w.first, diagram w.second, diagram w.third, diagram w.fourth, w.path)

def strip : Target → Words
  | (a, b, c, d, t) => ⟨a.word, b.word, c.word, d.word, t⟩

@[simp] theorem strip_enclose (w : Words) : strip (enclose w) = w := by
  simp [strip, enclose]

@[simp] theorem enclose_strip (t : Target) : enclose (strip t) = t := by
  simp [strip, enclose]

theorem enclose_weight (w : Words) : weight (enclose w) = w.size := by
  simp [weight, enclose, Words.size, border]; omega

def forward (d : Wicketed) : Target := enclose d.toBoundary.toMiddle.encode

def inverse (t : Target) : Wicketed := (strip t).decode.toPlacement.toRows

@[simp] theorem inverse_forward (d : Wicketed) : inverse (forward d) = d := by
  simp [forward, inverse]

@[simp] theorem forward_inverse (t : Target) : forward (inverse t) = t := by
  simp [forward, inverse]

theorem half_preserved (d : Wicketed) : d.half = weight (forward d) := by
  rw [forward, enclose_weight, ← middle_weight, ← Middle.weight,
    Placement.toPlacement_toMiddle, rows_boundary]

/-- Both inverse identities on the full types and the half-perimeter identity. -/
theorem ayyer_bijection :
    (∀ d : Wicketed, inverse (forward d) = d) ∧
    (∀ t : Target, forward (inverse t) = t) ∧
    (∀ d : Wicketed, d.half = weight (forward d)) :=
  ⟨inverse_forward, forward_inverse, half_preserved⟩

/-- In particular the maps restrict to inverse bijections at every size. -/
theorem fixed_half (n : Nat) :
    ∃ f : {d : Wicketed // d.half = n} → {t : Target // weight t = n},
    ∃ g : {t : Target // weight t = n} → {d : Wicketed // d.half = n},
    (∀ d, g (f d) = d) ∧ (∀ t, f (g t) = t) := by
  refine ⟨fun d => ⟨forward d.val, (half_preserved d.val).symm.trans d.property⟩,
    fun t => ⟨inverse t.val, by rw [half_preserved, forward_inverse, t.property]⟩, ?_, ?_⟩
  · intro d; exact Subtype.ext (inverse_forward _)
  · intro t; exact Subtype.ext (forward_inverse _)

#print axioms Wicket.ayyer_bijection
#print axioms Wicket.fixed_half

end Wicket
