import PlanarGeom

namespace SquareTwist

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem whole_edges_sep (e : AllEdge) : ∀ f : AllEdge, e=f ∨ EdgeSep (wholeEdge e) (wholeEdge f) := by
  fin_cases e <;> decide

theorem no_open_edge_crossing {e f : AllEdge} (hne : e≠f) {p : P} (he : edgeOpen (wholeEdge e) p) (hf : edgeOpen (wholeEdge f) p) : False :=
  edge_sep_disjoint ((whole_edges_sep e f).resolve_left hne) he hf

lemma whole_edge_nontrivial (e : AllEdge) : (wholeEdge e).a≠(wholeEdge e).b := by fin_cases e <;> decide

end SquareTwist
