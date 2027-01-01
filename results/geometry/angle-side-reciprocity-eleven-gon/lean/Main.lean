import Contraction
import Reciprocal

namespace ASR
open Complex

noncomputable def interior (P : Polygon) (i : Fin 11) : ℝ := Real.pi-P.angle i
theorem interior_eq_iff (P : Polygon) (i j : Fin 11) :
    interior P i=interior P j ↔ P.angle i=P.angle j := by
  unfold interior
  constructor <;> intro h <;> linarith

theorem actual_length (P : Polygon) (i : Fin 11) :
    ‖P.vertex (next i)-P.vertex i‖=P.length i := by
  rw [P.edge_eq,norm_mul,P.dir_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (P.length_pos i)]

theorem identified_turn {a b : ℝ} (ha : 0<a ∧ a<Real.pi) (hb : 0<b ∧ b<Real.pi)
    (h : unit a=unit b) : a=b := by
  have hc := congrArg Complex.re h
  simp only [unit_re] at hc
  exact Real.strictAntiOn_cos.injOn ⟨ha.1.le,ha.2.le⟩ ⟨hb.1.le,hb.2.le⟩ hc

theorem pattern_palette (L : Fin 11→ℝ)
    (h : ∀ i j, L i=L j ↔ label i.val=label j.val) :
    ∃ a b c : ℝ, a≠c ∧ ∀ i, L i=palette a b c (label i.val) := by
  refine ⟨L 0,L 2,L 4,?_,?_⟩
  · intro e
    have H := (h 0 4).mp e
    change (0:Fin 3)=2 at H
    exact (by decide : (0:Fin 3)≠2) H
  · intro i
    fin_cases i <;> norm_num [palette,label,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;>
      first
      | exact (h _ 0).mpr (by decide)
      | exact (h _ 2).mpr (by decide)
      | exact (h _ 4).mpr (by decide)

/-- Equality of side lengths up to shift, reversal and choice of letter names. -/
def HasSidePattern (P : Polygon) : Prop :=
  ∃ k : Fin 11,
    (∀ i j : Fin 11,P.length (rot k i)=P.length (rot k j) ↔ label i.val=label j.val) ∨
    (∀ i j : Fin 11,P.length (rev k i)=P.length (rev k j) ↔ label i.val=label j.val)

/-- Equiangular convex polygons cannot have the three-class side pattern. -/
theorem no_equiangular (P : Polygon) (h : ∀ i j, interior P i=interior P j) :
    ¬HasSidePattern P := by
  intro hp
  have ht : ∀ i, P.angle i=P.angle 0 := fun i ↦ (interior_eq_iff P i 0).mp (h i 0)
  obtain ⟨k,hp|hp⟩ := hp
  · obtain ⟨a,b,c,hac,hs⟩ := pattern_palette (fun i ↦ P.length (rot k i)) hp
    exact no_reciprocal P (P.angle 0) ht k a b c hac (Or.inl hs)
  · obtain ⟨a,b,c,hac,hs⟩ := pattern_palette (fun i ↦ P.length (rev k i)) hp
    exact no_reciprocal P (P.angle 0) ht k a b c hac (Or.inr hs)

/-- An actual strictly convex equilateral eleven-gon has the specified angle
    pattern, and no equiangular convex eleven-gon has that side pattern. -/
theorem eleven_gon :
    (∃ P : Polygon,
      (∀ i, ‖P.vertex (next i)-P.vertex i‖=1) ∧
      ∀ i j, interior P i=interior P j ↔ label i.val=label j.val) ∧
    ∀ P : Polygon, (∀ i j, interior P i=interior P j) → ¬HasSidePattern P := by
  obtain ⟨w,hw,hf⟩ := zero_exists
  obtain ⟨he,hp⟩ := equilateral_pattern w hw hf
  refine ⟨⟨polygon w hw hf,?_,?_⟩,no_equiangular⟩
  · intro i; rw [actual_length,he i]
  · intro i j
    rw [interior_eq_iff,hp]

#print axioms ASR.eleven_gon
#print axioms ASR.no_equiangular
#print axioms ASR.identified_turn
#print axioms ASR.actual_length
#print axioms ASR.canonical_obstruction
#print axioms ASR.determinant
#print axioms ASR.zero_exists
#print axioms ASR.support_all
#print axioms ASR.center_bounds
#print axioms ASR.sin_rem
#print axioms ASR.cos_rem
end ASR
