import LocalFold
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecificLimits.Basic

namespace SquareTwist

open Set Filter
open scoped Topology

lemma cross_continuous (a b : P) : Continuous (cross a b) := by
  unfold cross
  exact ((continuous_const.mul (continuous_snd.sub continuous_const))).sub
    (continuous_const.mul (continuous_fst.sub continuous_const))

lemma openQ_isOpen (q : Quad) : IsOpen {p : P | openQ q p} := by
  have he : {p : P | openQ q p} = ⋂ i : Fin 4, {p : P | 0<cross (rp (q i)) (rp (q (i+1))) p} := by ext p; simp [openQ]
  rw [he]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (cross_continuous _ _))

lemma closedQ_isClosed (q : Quad) : IsClosed {p : P | closedQ q p} := by
  have he : {p : P | closedQ q p} = ⋂ i : Fin 4, {p : P | 0≤cross (rp (q i)) (rp (q (i+1))) p} := by ext p; simp [closedQ]
  rw [he]
  exact isClosed_iInter (fun i => isClosed_le continuous_const (cross_continuous _ _))

lemma mix_continuous (a b : P) : Continuous (mix a b) := by
  unfold mix
  exact (((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)).prodMk
    (((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const))

/-- The actual closed polygon is the closure of its open interior. -/
theorem closure_openQ {q : Quad} (h : StrictQuad q) : closure {p : P | openQ q p}={p : P | closedQ q p} := by
  apply le_antisymm
  · exact closure_minimal (fun _ hp=>open_closed hp) (closedQ_isClosed q)
  · intro p hp
    let c := mix (rp (q 0)) (rp (q 2)) (1/2)
    have hc : openQ q c := center_open h
    have hl := (mix_continuous p c).continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    change Tendsto (fun n : ℕ => mix p c (1/(n+1:ℝ))) atTop (𝓝 (mix p c 0)) at hl
    have he : mix p c 0=p := by apply Prod.ext <;> simp [mix]
    rw [he] at hl
    apply mem_closure_of_tendsto hl
    filter_upwards with n
    exact closed_open_mix hp hc (by positivity) ((div_le_one (by positivity : 0<(n:ℝ)+1)).mpr (by exact le_add_of_nonneg_left (Nat.cast_nonneg n)))

lemma open_face_not_other_closed {f g : Face} (hne : f≠g) {p : P} (hf : openQ (faceQuad f) p) (hg : closedQ (faceQuad g) p) : False := by
  have hg' : p∈closure {x:P | openQ (faceQuad g) x} := by rwa [closure_openQ (face_strict g)]
  have hn := (mem_closure_iff_nhds.mp hg') {x:P | openQ (faceQuad f) x} ((openQ_isOpen _).mem_nhds hf)
  obtain ⟨x,hxf,hxg⟩ := hn
  exact interior_disjoint hne hxf hxg

/-- The open polygons are exactly the components away from the listed edges:
coverage and the exact boundary identity show that no other geometric face is hidden. -/
def SheetEdges (p : P) : Prop := ∃ e ∈ creaseEdges ∪ boundaryEdges, edgeSeg e p

lemma face_side_contains {f : Face} {i : Fin 4} {p : P} : edgeSeg (faceSide f i) p ↔
    seg (rp (faceQuad f i)) (rp (faceQuad f (i+1))) p := canon_segment _ _ _

lemma faceSide_in_set (f : Face) (i : Fin 4) : faceSide f i ∈ allFaceSides := by
  unfold allFaceSides; apply List.mem_toFinset.mpr
  exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨f,rfl⟩,List.mem_ofFn.mpr ⟨i,rfl⟩⟩

lemma face_edges_exact (e : Edge) : e∈creaseEdges ∪ boundaryEdges ↔ ∃ f : Face, ∃ i : Fin 4,e=faceSide f i := by
  rw [← all_sides_exact]; unfold allFaceSides
  constructor
  · intro he
    obtain ⟨L,hL,hmem⟩ := List.mem_flatten.mp (List.mem_toFinset.mp he)
    obtain ⟨f,rfl⟩ := List.mem_ofFn.mp hL
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hmem
    exact ⟨f,i,hi.symm⟩
  · rintro ⟨f,i,rfl⟩
    exact List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨f,rfl⟩,List.mem_ofFn.mpr ⟨i,rfl⟩⟩)

theorem sheet_complement_faces (p : P) : Paper p ∧ ¬SheetEdges p ↔ ∃ f : Face, openQ (faceQuad f) p := by
  constructor
  · rintro ⟨hp,he⟩
    obtain ⟨f,hf⟩ := paper_covered hp
    refine ⟨f,?_⟩
    by_contra hn
    obtain ⟨i,hi⟩ := (quad_boundary (face_strict f) p).mp ⟨hf,hn⟩
    exact he ⟨faceSide f i,(face_edges_exact _).mpr ⟨f,i,rfl⟩,face_side_contains.mpr hi⟩
  · rintro ⟨f,hf⟩
    refine ⟨closed_face_in_paper (open_closed hf),?_⟩
    rintro ⟨e,he,hseg⟩
    obtain ⟨g,i,rfl⟩ := (face_edges_exact e).mp he
    have hs := face_side_contains.mp hseg
    have hg := edge_in_closed (face_strict g) hs
    by_cases hfg : f=g
    · subst g; exact (ne_of_gt (hf i)) (edge_cross_zero hs)
    · exact open_face_not_other_closed hfg hf hg

/-- The open faces are connected (in fact convex) and mutually disjoint. -/
lemma face_connected (f : Face) : IsConnected {p : P | openQ (faceQuad f) p} :=
  (openQ_convex _).isConnected (face_nonempty f)

end SquareTwist
