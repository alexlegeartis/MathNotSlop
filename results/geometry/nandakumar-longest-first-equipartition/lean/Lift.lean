import Finite
open Set MeasureTheory
open scoped ENNReal
namespace GreedyCut
lemma embed_seg (x y : Pt) :
    toEuclid '' segment ℝ x y = segment ℝ (toEuclid x) (toEuclid y) := by
  have lin (a b : ℝ) : toEuclid (a • x + b • y) = a • toEuclid x + b • toEuclid y := by
    ext j
    fin_cases j <;> simp [toEuclid]
  ext z
  constructor
  · rintro ⟨_,⟨a,b,ha,hb,h,rfl⟩,rfl⟩
    exact ⟨a,b,ha,hb,h,(lin a b).symm⟩
  · rintro ⟨a,b,ha,hb,h,rfl⟩
    exact ⟨_,⟨a,b,ha,hb,h,rfl⟩,lin a b⟩
lemma derive_per {A B K : Set Pt} {x y : Pt} (a : bodyR A) (b : bodyR B)
    (d : Disjoint (interior A) (interior B)) (cover : A ∪ B = K)
    (seam : A ∩ B = segment ℝ x y) (ends : frontier K ∩ segment ℝ x y ⊆ {x,y})
    (fk : H1 (bdR K) ≠ ∞) :
    perR A + perR B = perR K + 2 * dist (toEuclid x) (toEuclid y) := by
  have inj : Function.Injective toEuclid := by
    intro p q h
    apply Prod.ext
    · exact congrArg (fun z : Plane => z 0) h
    · exact congrArg (fun z : Plane => z 1) h
  have ct : Continuous toEuclid := by
    rw [Metric.continuous_iff]
    intro p ε hε
    refine ⟨ε/2,by linarith,?_⟩
    intro q hq
    rw [metric_eq, Real.sqrt_lt' hε]
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,abs_lt,abs_lt] at hq
    unfold lenSq
    nlinarith [mul_pos (sub_pos.mpr hq.1.2) (sub_pos.mpr hq.1.1),
      mul_pos (sub_pos.mpr hq.2.2) (sub_pos.mpr hq.2.1)]
  have meas (U : Set Pt) (hu : bodyR U) : MeasurableSet (bdR U) :=
    ((hu.1.of_isClosed_subset isClosed_frontier hu.1.isClosed.frontier_subset).image ct).isClosed.measurableSet
  obtain ⟨u,i⟩ := seam_frontiers a.1.isClosed b.1.isClosed
    ((a.2.1.closure_interior_eq_closure_of_nonempty_interior a.2.2).trans a.1.isClosed.closure_eq)
    ((b.2.1.closure_interior_eq_closure_of_nonempty_interior b.2.2).trans b.1.isClosed.closure_eq)
    d cover
  have U : bdR A ∪ bdR B = bdR K ∪ segment ℝ (toEuclid x) (toEuclid y) := by
    unfold bdR
    rw [← image_union,u,seam,image_union,embed_seg]
  have I : bdR A ∩ bdR B = segment ℝ (toEuclid x) (toEuclid y) := by
    unfold bdR
    rw [← image_inter inj,i,seam,embed_seg]
  obtain ⟨fa,fb⟩ := fin_pieces fk U
  refine seam_length (meas B b) (I ▸ (meas A a).inter (meas B b)) fa fb fk U I ?_
  unfold bdR
  rw [← embed_seg, ← image_inter inj]
  rintro _ ⟨z,hz,rfl⟩
  rcases ends hz with e|e
  · exact Or.inl (congrArg toEuclid e)
  · exact Or.inr (congrArg toEuclid e)
end GreedyCut
