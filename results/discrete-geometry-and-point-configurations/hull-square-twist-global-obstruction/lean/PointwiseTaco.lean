import PointwiseBase

namespace SquareTwist

open Set Metric
open scoped Topology

lemma closed_of_adj_side {e : CreaseID} {u : Face} (hu : u∈adjFaces (crease e).full.edge) {x : P}
    (hx : edgeSeg (crease e).full.edge x) : closedQ (faceQuad u) x := by
  have he := (Finset.mem_filter.mp hu).2
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp he)
  rw [←hj] at hx
  exact edge_in_closed (face_strict u) (face_side_contains.mp hx)

/-- Straight interpolations approach their starting points simultaneously. -/
lemma small_simultaneous_mix (x a b z c : P) {ε : ℝ} (hε : 0<ε) :
  ∃ s : ℝ, 0<s ∧ s≤1 ∧ dist (mix x a s) x<ε ∧ dist (mix x b s) x<ε ∧ dist (mix z c s) z<ε := by
  let S : Set ℝ := {s | dist (mix x a s) x<ε ∧ dist (mix x b s) x<ε ∧ dist (mix z c s) z<ε}
  have ho : IsOpen S := (isOpen_lt ((mix_continuous x a).dist continuous_const) continuous_const).inter
    ((isOpen_lt ((mix_continuous x b).dist continuous_const) continuous_const).inter
      (isOpen_lt ((mix_continuous z c).dist continuous_const) continuous_const))
  have he (v w : P) : mix v w 0=v := by apply Prod.ext <;> simp [mix]
  have hz : (0:ℝ)∈S := by simp [S,he,hε]
  obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp ho 0 hz
  let s := min (δ/2) (1/2)
  have hs : 0<s := lt_min (by positivity) (by norm_num)
  have hsd : s<δ := (min_le_left _ _).trans_lt (by linarith)
  have hs1 : s≤1 := (min_le_right _ _).trans (by norm_num)
  have hb' : s∈ball (0:ℝ) δ := by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hs]; exact hsd
  exact ⟨s,hs,hs1,hb hb'⟩

/-- A strict real crease/face incidence and a common open triple imply the
pointwise taco equality, then the extracted facewise comparison equality.
Interpolate toward the crease so the pointwise local condition applies in an
arbitrarily small neighborhood; this does not assume the facewise rule. -/
theorem pointwise_taco_from_strict (F : PointwiseNecessaryFold) {e u v k} (ha : Adj e u v)
    (hku : k≠u) (hkv : k≠v) (hi : CreaseMeetsOpen F.maps e u k) (ht : TripleOverlap F.maps u v k) :
    F.above u k=F.above v k := by
  obtain ⟨p,⟨x,hx,hxu⟩,⟨z,hz,hzk⟩⟩ := hi
  obtain ⟨q,⟨a,ha',hpa⟩,⟨b,hb',hpb⟩,⟨c,hc',hpc⟩⟩ := ht
  have hxcl : edgeSeg (crease e).full.edge x := by
    obtain ⟨s,hs,hs1,rfl⟩ := hx; exact ⟨s,hs.le,hs1.le,rfl⟩
  have hxu' := closed_of_adj_side ha.2.1 hxcl
  have hxv' := closed_of_adj_side ha.2.2 hxcl
  obtain ⟨ε,hε,hloc⟩ := F.local_taco e u v k ha hku hkv x z hx hz (hxu.trans hzk.symm)
  obtain ⟨s,hs,hs1,hd1,hd2,hd3⟩ := small_simultaneous_mix x a b z c hε
  have hu : PairOK F.maps u k (mix x a s) (mix z c s) := by
    refine ⟨closed_open_mix hxu' ha' hs hs1,open_mix hz hc' hs.le hs1,?_⟩
    rw [Affine.eval_mix,Affine.eval_mix,hxu,hpa,hzk,hpc]
  have hv : PairOK F.maps v k (mix x b s) (mix z c s) := by
    refine ⟨closed_open_mix hxv' hb' hs hs1,open_mix hz hc' hs.le hs1,?_⟩
    rw [Affine.eval_mix,Affine.eval_mix,← F.toSourceGeometry.agree_open ha hx,hxu,hpb,hzk,hpc]
  rw [pointwise_above_agrees F hku.symm hu,pointwise_above_agrees F hkv.symm hv]
  exact hloc _ _ _ hu hv hd1 hd2 hd3

theorem pointwise_six_tacos (F : PointwiseNecessaryFold) (i : Fin 6) : F.above (inc i).u (inc i).third=F.above (inc i).v (inc i).third :=
  pointwise_taco_from_strict F (inc_adj i).1 (inc_adj i).2.1 (inc_adj i).2.2
    (geometry_strict_incidence F.toSourceGeometry i) (geometry_triple_overlap F.toSourceGeometry i)

lemma pointwise_reverse_tacos (F : PointwiseNecessaryFold) (i : Fin 6) :
    F.above (inc i).third (inc i).u=F.above (inc i).third (inc i).v := by
  have h := geometry_triple_overlap F.toSourceGeometry i
  rw [pointwise_antisymm F (inc_adj i).2.1 (triple_pair_ut h).symm,
      pointwise_antisymm F (inc_adj i).2.2 (triple_pair_vt h).symm,pointwise_six_tacos F i]

lemma pointwise_order_chain (F : PointwiseNecessaryFold) : F.above B A=F.above C D := by
  have h1 : F.above B A=F.above R A := pointwise_six_tacos F 0
  have h2 : F.above R A=F.above R B := pointwise_reverse_tacos F 1
  have h3 : F.above R B=F.above D B := pointwise_six_tacos F 2
  have h4 : F.above D B=F.above D R := pointwise_reverse_tacos F 3
  have h5 : F.above D R=F.above C R := pointwise_six_tacos F 4
  have h6 : F.above C R=F.above C D := pointwise_reverse_tacos F 5
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))

lemma pointwise_same_mountain (F : PointwiseNecessaryFold) : F.above B A=F.above D C := by
  have ho1 : Overlap F.maps A B := triple_pair_uv (geometry_triple_overlap F.toSourceGeometry 1)
  have ho2 : Overlap F.maps D C := triple_pair_uv (geometry_triple_overlap F.toSourceGeometry 4)
  have hB := pointwise_mv F adjAB.symm ho1.symm
  have hD := pointwise_mv F adjDC ho2
  have hs : (F.maps B).det=(F.maps D).det := by rw [F.opposite eRD R D adjRD,F.opposite eBR B R adjBR]; ring
  rw [mountainAB] at hB
  rw [mountainDC,←hs] at hD
  have hiff := hB.trans hD.symm
  cases h1 : F.above B A <;> cases h2 : F.above D C <;> simp_all

/-- The same contradiction is independently derived in the pointwise model.
No global facewise order or global transitivity has been postulated. -/
theorem no_pointwise_flat_fold : ¬Nonempty PointwiseNecessaryFold := by
  rintro ⟨F⟩
  have he := (pointwise_same_mountain F).symm.trans (pointwise_order_chain F)
  have hDC : Overlap F.maps D C := triple_pair_uv (geometry_triple_overlap F.toSourceGeometry 4)
  have ha := pointwise_antisymm F (u:=D) (v:=C) (by decide) hDC
  rw [he] at ha
  cases h : F.above C D <;> simp [h] at ha

theorem full_hull_counterexample :
    (∀ v ∈ endpoints, InteriorZ v → ∃ p i : Fin 4, v=diamondVertex p i ∧ Nonempty (PhysicalLocalState p i)) ∧
    (∀ v ∈ endpoints, ¬InteriorZ v → incidentCount v=1) ∧
    ¬Nonempty GlobalFacewiseFold ∧ ¬Nonempty PointwiseNecessaryFold :=
  ⟨hull_physical_counterexample.1,hull_physical_counterexample.2.1,no_global_flat_fold,no_pointwise_flat_fold⟩

end SquareTwist
