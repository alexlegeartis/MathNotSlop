import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.List
namespace BLCube
open Finset
variable {V W : Type*} {d : ℕ}
def flip (u : Fin d → Bool) (i : Fin d) := Function.update u i (!u i)
def lift (f : V → W) (z : V × (Fin d → Bool)) := f z.1
lemma lift_range (f : V → W) :
    Set.range (lift (d := d) f) = Set.range f := by
  ext y
  constructor
  · rintro ⟨⟨v,u⟩,rfl⟩
    exact ⟨v,rfl⟩
  · rintro ⟨v,rfl⟩
    exact ⟨(v,fun _ => false),rfl⟩
lemma equation (hd : 0 < d) (f : V → ℝ) (v : V) (u : Fin d → Bool)
    (s : Finset V) (w : V → ℝ) (h : ∑ a ∈ s, w a * f a = f v) :
    (∑ a ∈ s, (w a / 2) * lift f (a,u)) +
    (∑ i : Fin d, (1/(2*(d:ℝ))) * lift f (v,flip u i)) = lift f (v,u) := by
  have hn : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold lift
  simp only [div_mul_eq_mul_div, ← Finset.sum_div,h, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  <;> ring
lemma equation_list (hd : 0<d) (f : V→ℝ) (v : V) (u : Fin d→Bool)
    (L : List (V×ℝ)) (h : (L.map fun w=>w.2*f w.1).sum=f v) :
    (L.map fun w=>(w.2/2)*lift f (w.1,u)).sum +
    (∑ i : Fin d, (1/(2*(d:ℝ)))*lift f (v,flip u i))=lift f (v,u) := by
  have hn : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : ∀ w : V×ℝ, w.2/2*lift f (w.1,u)=(1/2)*(w.2*f w.1) := by intro w; simp [lift]; ring
  simp_rw [he,List.sum_map_mul_left,h,lift,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [hn] <;> ring
lemma rev_horizontal (p q w z : ℝ) (e : p*w=q*z) : p*(w/2)=q*(z/2) := by
  rw [← mul_div_assoc, ← mul_div_assoc, e]
lemma flip_inv (u : Fin d → Bool) (i : Fin d) : flip (flip u i) i = u := by
  funext j
  by_cases h : j=i <;> simp [flip,h]
end BLCube
