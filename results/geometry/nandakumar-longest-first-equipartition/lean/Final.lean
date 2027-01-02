import PolygonGeometry
import Actual
import ExistsCap
namespace GreedyCut
open Set
noncomputable section
/-- The vertex endpoint reduction, with arbitrary positive cut area and actual
Lebesgue area admissibility, including existence of a maximum. -/
theorem longest_vertex_chord (f : ShoelaceInput) {n : ℕ} {v : Fin n→Pt} (h : cyclicCCW v)
    {a : ℝ} (ha : 0<a) (hb : a<areaR (region v)) :
    (∃ x y, longestR (region v) a x y) ∧
    ∀ x y, longestR (region v) a x y → ∃ i, x=v i ∨ y=v i := by
  have P := polygon_facts f h (by linarith [(f v h).1])
  have hex := cap_exists v h.1 (a:=2*a) (by linarith) (by linarith [(f v h).1])
  obtain ⟨i,j,s,t,L⟩ := longest_exists hex
  constructor
  · refine ⟨edge v i s,edge v j t,realizeR P ha hb L.1,?_⟩
    intro x y g
    obtain ⟨A,B,S,e⟩:=g
    obtain ⟨k,l,u,w,H,Hxy⟩:=extractR P S
    rw [e] at H
    have H' := L.2 k l u w H
    rw [metric_eq,metric_eq]
    rcases Hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Real.sqrt_le_sqrt H'
    · rw [len_symm]; exact Real.sqrt_le_sqrt H'
  · intro x y g
    obtain ⟨A,B,S,e⟩:=g.1
    obtain ⟨i,j,s,t,H,Hxy⟩:=extractR P S
    rw [e] at H
    have H' : isLongest v (2*a) i j s t := by
      refine ⟨H,?_⟩
      intro k l u w hh
      have z := g.2 _ _ (realizeR P ha hb hh)
      rw [metric_eq,metric_eq,Real.sqrt_le_sqrt_iff (length_nonneg x y)] at z
      rcases Hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact z
      · rwa [len_symm (edge v j t) (edge v i s)] at z
    have pin := longest_pinned (edge_distinct h) H'
    rcases Hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals
      rcases pin with rfl|rfl|rfl|rfl <;>
      first
      | exact ⟨i,Or.inl (edge_zero _ _)⟩
      | exact ⟨next i,Or.inl (edge_one _ _)⟩
      | exact ⟨j,Or.inr (edge_zero _ _)⟩
      | exact ⟨next j,Or.inr (edge_one _ _)⟩
      | exact ⟨i,Or.inr (edge_zero _ _)⟩
      | exact ⟨next i,Or.inr (edge_one _ _)⟩
      | exact ⟨j,Or.inl (edge_zero _ _)⟩
      | exact ⟨next j,Or.inl (edge_one _ _)⟩
/-- The counterexample for actual compact convex bodies, taking only the
standard ordered-polygon shoelace input. -/
theorem counterexample (f : ShoelaceInput) :
    ∃ U' V' W', ThirdsR (region quad) U' V' W' ∧
      (∃ U V W R x y z w, SplitR (region quad) U R x y ∧
        SplitR R V W z w ∧ areaR U=areaR (region quad)/3 ∧ areaR V=areaR R/2 ∧
        longestR (region quad) (areaR (region quad)/3) x y ∧ longestR R (areaR R/2) z w) ∧
      ∀ U V W R x y z w, SplitR (region quad) U R x y → SplitR R V W z w →
        areaR U=areaR (region quad)/3 → areaR V=areaR R/2 →
        longestR (region quad) (areaR (region quad)/3) x y →
        perR U + perR V + perR W < perR U' + perR V' + perR W' :=
  conditional_counterexample ⟨polygon_facts f quad_ccw (by rw [quad_area2]; norm_num),
    polygon_facts f rem_ccw (by rw [rem_area2]; norm_num),
    polygon_facts f alt_ccw (by rw [alt_area2]; norm_num)⟩
end
end GreedyCut
