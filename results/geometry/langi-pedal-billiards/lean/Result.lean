import Reflection
import Chord
import Converse
import Scope
namespace Langi
def Elliptical (D : Data) : Prop :=
  ∃ a b c : ℝ, 0<a ∧ 0<a*c-b^2 ∧ ∀ x, D.F x^2=PlanarJohn.quad a b c x
theorem langi_forward (john : PlanarJohn.JohnInput) (D : Data)
    (H : D.Billiard) : Elliptical D :=
  PlanarJohn.ellipse john D.F D.pos D.smul D.compact D.ball_convex D.ball_interior
    (D.transit_by_chords (D.reflections H))
theorem langi_converse (D : Data) (h : Elliptical D) : D.Billiard := by
  obtain ⟨a,b,c,ha,hdet,h⟩ := h
  exact D.quad_billiard h
theorem langi_pedal (john : PlanarJohn.JohnInput) (D : Data) :
    D.PedalProperty ↔ Elliptical D := by
  rw [D.critical_iff_billiard]
  exact ⟨langi_forward john D,langi_converse D⟩
end Langi
