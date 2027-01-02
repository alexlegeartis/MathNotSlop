import Mathlib.Tactic.Abel
import Base
namespace Langi.Data
variable (D : Data)
lemma chord_swap {x y : V} (hx : D.F x = 1) (hy : D.F y = 1) (hne : x ≠ y)
    (R : V →ₗ[ℝ] V) (iso : ∀ z, D.F (R z) = D.F z)
    (flip : R (x-y) = -(x-y)) (parallel : ∃ s : ℝ, R x - x = s • (x-y)) :
    R x = y := by
  obtain ⟨s,hs⟩ := parallel
  let t := s+1
  have e : R x = y + t • (x-y) := by
    unfold t
    rw [add_smul,one_smul,← hs]
    abel
  have f : R y = x + t • (x-y) := by
    rw [map_sub] at flip
    calc
      _ = R x - (R x - R y) := by abel
      _ = _ := by rw [flip,e]; abel
  have l := D.le y (R x)
  have u := D.le x (R y)
  rw [iso,hx,e,dot_add,dot_smul,dot_sub,D.self,hy] at l
  rw [iso,hy,f,dot_add,dot_smul,dot_sub,D.self,hx] at u
  have z : t = 0 := by
    rcases lt_trichotomy t 0 with neg|eq|pos
    · have p := mul_pos_of_neg_of_neg neg (sub_neg.mpr (D.strict_support hy hx hne.symm))
      linarith
    · exact eq
    · have p := mul_pos pos (sub_pos.mpr (D.strict_support hx hy hne))
      linarith
  simpa only [z,zero_smul,add_zero] using e
lemma transit_by_chords
    (refl : ∀ v : V, v ≠ 0 → ∃ R : V →ₗ[ℝ] V, Function.Involutive R ∧
      (∀ z, D.F (R z) = D.F z) ∧ R v = -v ∧ ∀ z, ∃ s : ℝ, R z-z = s • v) :
    ∀ x y, D.F x = 1 → D.F y = 1 →
      ∃ R : V →ₗ[ℝ] V, Function.Involutive R ∧ (∀ z, D.F (R z) = D.F z) ∧ R x = y := by
  intro x y hx hy
  by_cases he : x = y
  · exact ⟨LinearMap.id, fun _ => rfl, fun _ => rfl, he⟩
  obtain ⟨R,hr,hf,hv,hp⟩ := refl (x-y) (sub_ne_zero.mpr he)
  exact ⟨R,hr,hf,D.chord_swap hx hy he R hf hv (hp x)⟩
end Langi.Data
