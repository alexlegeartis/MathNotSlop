import PlanarityPairs

namespace SquareTwist

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem whole_vertices_sep (e : AllEdge) : ∀ f : AllEdge,
    ((wholeEdge f).a=(wholeEdge e).a ∨ (wholeEdge f).a=(wholeEdge e).b ∨ VertexOutside (wholeEdge e) (wholeEdge f).a) ∧
    ((wholeEdge f).b=(wholeEdge e).a ∨ (wholeEdge f).b=(wholeEdge e).b ∨ VertexOutside (wholeEdge e) (wholeEdge f).b) := by
  fin_cases e <;> decide

lemma edge_own_endpoint_not_open {e : Edge} (hne : e.a≠e.b) (p : ZP) (hp : p=e.a ∨ p=e.b) : ¬edgeOpen e (rp p) := by
  intro ho
  have haxis : ∃ k : Bool, xz k e.a≠xz k e.b := by
    by_contra hn
    push_neg at hn
    exact hne (Prod.ext (hn true) (hn false))
  obtain ⟨k,hk⟩ := haxis
  have hs := (edge_projection_bounds k ho).2.2 hk
  rw [←axis_cast] at hs
  rcases hp with rfl|rfl
  · have hs1 : (xz k e.a:ℝ)≤((min (xz k e.a) (xz k e.b):ℤ):ℝ) ∨ ((max (xz k e.a) (xz k e.b):ℤ):ℝ)≤(xz k e.a:ℝ) := by
      by_cases h : xz k e.a≤xz k e.b
      · left; rw [min_eq_left h]
      · right; rw [max_eq_left (le_of_not_ge h)]
    rcases hs1 with hs1|hs1
    · exact (not_lt_of_ge hs1) hs.1
    · exact (not_lt_of_ge hs1) hs.2
  · have hs1 : (xz k e.b:ℝ)≤((min (xz k e.a) (xz k e.b):ℤ):ℝ) ∨ ((max (xz k e.a) (xz k e.b):ℤ):ℝ)≤(xz k e.b:ℝ) := by
      by_cases h : xz k e.b≤xz k e.a
      · left; rw [min_eq_right h]
      · right; rw [max_eq_right (le_of_not_ge h)]
    rcases hs1 with hs1|hs1
    · exact (not_lt_of_ge hs1) hs.1
    · exact (not_lt_of_ge hs1) hs.2

/-- No vertex of the straight-line graph lies in any open edge. -/
theorem no_vertex_on_open_edge (e f : AllEdge) (v : ZP) (hv : v=(wholeEdge f).a ∨ v=(wholeEdge f).b) :
    ¬edgeOpen (wholeEdge e) (rp v) := by
  have hh : v=(wholeEdge e).a ∨ v=(wholeEdge e).b ∨ VertexOutside (wholeEdge e) v := by
    rcases hv with rfl|rfl
    · exact (whole_vertices_sep e f).1
    · exact (whole_vertices_sep e f).2
  rcases hh with hh|hh|hh
  · exact edge_own_endpoint_not_open (whole_edge_nontrivial e) v (Or.inl hh)
  · exact edge_own_endpoint_not_open (whole_edge_nontrivial e) v (Or.inr hh)
  · exact vertex_outside_open hh

lemma seg_cases {a b p : P} (h : seg a b p) : p=a ∨ p=b ∨ openSeg a b p := by
  obtain ⟨t,ht,ht1,rfl⟩ := h
  by_cases h0 : t=0
  · left; subst t; apply Prod.ext <;> simp [mix]
  · by_cases h1 : t=1
    · right; left; subst t; apply Prod.ext <;> simp [mix]
    · exact Or.inr (Or.inr ⟨t,lt_of_le_of_ne ht (fun h=>h0 h.symm),lt_of_le_of_ne ht1 h1,rfl⟩)

lemma rp_injective : Function.Injective rp := by
  intro a b h; apply Prod.ext
  · have he : (a.1:ℝ)=(b.1:ℝ) := congrArg Prod.fst h; exact_mod_cast he
  · have he : (a.2:ℝ)=(b.2:ℝ) := congrArg Prod.snd h; exact_mod_cast he

lemma edgeSeg_cases {e : Edge} {p : P} (h : edgeSeg e p) :
    (∃ v : ZP,(v=e.a ∨ v=e.b) ∧ p=rp v) ∨ edgeOpen e p := by
  rcases seg_cases h with h|h|h
  · exact Or.inl ⟨e.a,Or.inl rfl,h⟩
  · exact Or.inl ⟨e.b,Or.inr rfl,h⟩
  · exact Or.inr h

/-- Exact embedded planar straight-line graph: distinct closed edges intersect
only in a common endpoint. In particular no patch split point is a new vertex. -/
theorem edge_intersection_common_endpoint {e f : AllEdge} (hne : e≠f) {p : P}
    (he : edgeSeg (wholeEdge e) p) (hf : edgeSeg (wholeEdge f) p) :
    ∃ v : ZP, p=rp v ∧ (v=(wholeEdge e).a ∨ v=(wholeEdge e).b) ∧
      (v=(wholeEdge f).a ∨ v=(wholeEdge f).b) := by
  rcases edgeSeg_cases he with ⟨v,hv,rfl⟩|he'
  · rcases edgeSeg_cases hf with ⟨w,hw,heq⟩|hf'
    · have h := rp_injective heq; subst w
      exact ⟨v,rfl,hv,hw⟩
    · exact False.elim (no_vertex_on_open_edge f e v hv hf')
  · rcases edgeSeg_cases hf with ⟨w,hw,rfl⟩|hf'
    · exact False.elim (no_vertex_on_open_edge e f w hw he')
    · exact False.elim (no_open_edge_crossing hne he' hf')

end SquareTwist
