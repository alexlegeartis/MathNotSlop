import ConeOrder

namespace SquareTwist

lemma base_ray_point_0 (s : ℝ) : rayPoint (0,0) (baseDir 0) s=(0,s) := by change rayPoint (0,0) (0,1) s=_; simp [rayPoint]
lemma base_ray_point_1 (s : ℝ) : rayPoint (0,0) (baseDir 1) s=(-s,s) := by change rayPoint (0,0) (-1,1) s=_; simp [rayPoint]
lemma base_ray_point_2 (s : ℝ) : rayPoint (0,0) (baseDir 2) s=(-s,-s) := by change rayPoint (0,0) (-1,-1) s=_; simp [rayPoint]
lemma base_ray_point_3 (s : ℝ) : rayPoint (0,0) (baseDir 3) s=(s,0) := by change rayPoint (0,0) (1,0) s=_; simp [rayPoint]

lemma base_ray_not_cone {r k : Fin 4} {x : P} (hr : OnRay (0,0) (baseDir r) x) (hk : BaseCone k x) : False := by
  obtain ⟨s,hs,rfl⟩ := hr
  have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by fin_cases r <;> decide
  have hk' : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by fin_cases k <;> decide
  rcases hr with rfl|rfl|rfl|rfl <;> rcases hk' with rfl|rfl|rfl|rfl <;>
    (simp only [base_ray_point_0,base_ray_point_1,base_ray_point_2,base_ray_point_3,base_cone_0,base_cone_1,base_cone_2,base_cone_3,Prod.fst,Prod.snd] at hk; obtain ⟨h1,h2⟩ := hk; linarith)

lemma actual_ray_not_cone (p i : Fin 4) {r k : Fin 4} {x : P}
    (hr : OnRay (diamondVertex p i) (rayDir p i r) x) (hk : ActualCone p i k x) : False :=
  base_ray_not_cone ((frame_ray_iff p i r x).mp hr) ((frame_cone_iff p i k x).mp hk)

lemma physical_local_crease_image (p i r : Fin 4) {x : P}
    (h : OnRay (diamondVertex p i) (rayDir p i r) x) : OnRay (0,0) (targetDir r) ((localMap p i r).eval x) := by
  obtain ⟨s,hs,rfl⟩ := h; exact ⟨s,hs,localMap_ray_current p i r s⟩

/-- Genuine local state of the actual Euclidean crease graph. The neighborhood
is a small square in the product metric (hence lies in the original sheet),
whose interior is cut into four convex sectors by the actual labeled rays.
The explicit maps are genuine rigid transformations of the respective sectors.
The ranks obey the source noncrossing conditions on all overlapping images,
not merely the alternating angle sum and the count of M/V labels. -/
structure PhysicalLocalState (p i : Fin 4) where
  radius : ℝ
  radius_pos : 0<radius
  neighborhood : ∀ x : P, dist x (rp (diamondVertex p i))<radius → Paper x ∧
    ∀ m : MV, foldedCreaseUnion m x ↔ ∃ r : Fin 4, rayMV r=m ∧ OnRay (diamondVertex p i) (rayDir p i r) x
  cover : ∀ x : P, (∃ r : Fin 4,ActualCone p i r x) ∨ ∃ r : Fin 4,OnRay (diamondVertex p i) (rayDir p i r) x
  sector_disjoint : ∀ r k, r≠k → ∀ x, ActualCone p i r x → ActualCone p i k x → False
  ray_boundary : ∀ r k x,OnRay (diamondVertex p i) (rayDir p i r) x → ActualCone p i k x → False
  rigid : ∀ r, Rigid (localMap p i r)
  join : ∀ r x, OnRay (diamondVertex p i) (rayDir p i r) x →
    (localMap p i r).eval x=(localMap p i (r+3)).eval x
  opposite : ∀ r,(localMap p i (r+3)).det= -(localMap p i r).det
  exact_image : ∀ r x,(∃ y,ActualCone p i r y ∧ (localMap p i r).eval y=x) ↔ TargetCone r x
  actual_mvs : ∀ r,(physicalRank p r>physicalRank p (r+3)) ↔
    (((localMap p i r).det>0) ↔ (crease (rayEdge p i r)).full.mv=MV.M)
  antisymm : ∀ r k,r≠k → (physicalRank p r>physicalRank p k ↔ ¬physicalRank p k>physicalRank p r)
  transitive : ∀ r k l,physicalRank p r>physicalRank p k → physicalRank p k>physicalRank p l → physicalRank p r>physicalRank p l
  taco : ∀ r k,r≠k → k≠r+3 → ∀ x y,OnRay (diamondVertex p i) (rayDir p i r) x → ActualCone p i k y →
    (localMap p i r).eval x=(localMap p i k).eval y →
    (physicalRank p r>physicalRank p k ↔ physicalRank p (r+3)>physicalRank p k)
  no_taco_taco : ∀ r k,r≠k → ∀ x y,OnRay (diamondVertex p i) (rayDir p i r) x →
    OnRay (diamondVertex p i) (rayDir p i k) y → (localMap p i r).eval x=(localMap p i k).eval y → (localMap p i r).eval x=(0,0)

/-- A fully geometric local-fold certificate for all 16 interior vertices. -/
theorem physical_local_valid (p i : Fin 4) : Nonempty (PhysicalLocalState p i) := by
  obtain ⟨ε,hε,hnear⟩ := actual_local_rays p i
  refine ⟨{
    radius := ε
    radius_pos := hε
    neighborhood := hnear
    cover := actual_cone_cover p i
    sector_disjoint := fun r k hne x=>actual_cone_disjoint p i hne
    ray_boundary := fun r k x=>actual_ray_not_cone p i
    rigid := localMap_rigid p i
    join := fun r x=>localMap_join p i r
    opposite := local_physical_opposite p i
    exact_image := local_target_image p i
    actual_mvs := local_physical_mv p i
    antisymm := ?_
    transitive := fun _ _ _ h1 h2=>lt_trans h2 h1
    taco := ?_
    no_taco_taco := ?_ }⟩
  · intro r k hne
    constructor
    · exact fun h=>not_lt_of_ge h.le
    · intro h
      rcases lt_trichotomy (physicalRank p r) (physicalRank p k) with hh|hh|hh
      · exact False.elim (h hh)
      · exact False.elim (hne (physical_rank_inj p hh))
      · exact hh
  · intro r k hr hk x y hx hy he
    have hb := (local_target_image p i k ((localMap p i k).eval y)).mp ⟨y,hy,rfl⟩
    rw [←he] at hb
    exact physical_taco p r k (Ne.symm hr) hk (physical_local_crease_image p i r hx) hb
  · intro r k hne x y hx hy he
    apply target_rays_intersect_origin hne (physical_local_crease_image p i r hx)
    rw [he]; exact physical_local_crease_image p i k hy

/-- The locally flat-foldable but not globally flat-foldable counterexample,
with the actual Euclidean local state as well as the independently checked
angular certificate. -/
theorem hull_physical_counterexample :
    (∀ v ∈ endpoints, InteriorZ v → ∃ p i : Fin 4, v=diamondVertex p i ∧ Nonempty (PhysicalLocalState p i)) ∧
    (∀ v ∈ endpoints, ¬InteriorZ v → incidentCount v=1) ∧ ¬Nonempty GlobalFacewiseFold := by
  refine ⟨?_,boundary_vertex_single,no_global_flat_fold⟩
  intro v hv hi
  obtain ⟨p,i,hv',_⟩ := every_interior_vertex_local v hv hi
  exact ⟨p,i,hv',physical_local_valid p i⟩

end SquareTwist
