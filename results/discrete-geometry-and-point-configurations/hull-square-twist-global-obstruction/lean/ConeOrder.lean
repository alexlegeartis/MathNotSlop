import Cones

namespace SquareTwist

lemma target_cone_0 (x : P) : TargetCone 0 x ↔ 0<x.2 ∧ x.2<x.1 := by
  change OpenCone (0,0) (rp (targetDir 0)) (rp (targetDir 1)) x ↔ _
  rw [show rp (targetDir 0)=(1,0) by change rp (1,0)=(1,0); norm_num [rp],
      show rp (targetDir 1)=(1,1) by change rp (1,1)=(1,1); norm_num [rp]]
  constructor
  · rintro ⟨s,t,hs,ht,rfl⟩; simp [conePoint]; exact ⟨by linarith,by linarith⟩
  · rintro ⟨h1,h2⟩
    refine ⟨x.1-x.2,x.2,by linarith,h1,Prod.ext ?_ ?_⟩ <;> simp [conePoint] <;> ring
lemma target_cone_1 (x : P) : TargetCone 1 x ↔ -x.1<x.2 ∧ x.2<x.1 := by
  change OpenCone (0,0) (rp (targetDir 1)) (rp (targetDir 2)) x ↔ _
  rw [show rp (targetDir 1)=(1,1) by change rp (1,1)=(1,1); norm_num [rp],
      show rp (targetDir 2)=(1,-1) by change rp (1,-1)=(1,-1); norm_num [rp]]
  constructor
  · rintro ⟨s,t,hs,ht,rfl⟩; simp [conePoint]; exact ⟨by linarith,by linarith⟩
  · rintro ⟨h1,h2⟩
    refine ⟨(x.1+x.2)/2,(x.1-x.2)/2,by linarith,by linarith,Prod.ext ?_ ?_⟩ <;> simp [conePoint] <;> ring
lemma target_cone_2 (x : P) : TargetCone 2 x ↔ 0<x.1 ∧ -x.1<x.2 := by
  change OpenCone (0,0) (rp (targetDir 2)) (rp (targetDir 3)) x ↔ _
  rw [show rp (targetDir 2)=(1,-1) by change rp (1,-1)=(1,-1); norm_num [rp],
      show rp (targetDir 3)=(0,1) by change rp (0,1)=(0,1); norm_num [rp]]
  constructor
  · rintro ⟨s,t,hs,ht,rfl⟩; simp [conePoint]; exact ⟨by linarith,by linarith⟩
  · rintro ⟨h1,h2⟩
    refine ⟨x.1,x.1+x.2,h1,by linarith,Prod.ext ?_ ?_⟩ <;> simp [conePoint] <;> ring
lemma target_cone_3 (x : P) : TargetCone 3 x ↔ 0<x.1 ∧ 0<x.2 := by
  change OpenCone (0,0) (rp (targetDir 3)) (rp (targetDir 0)) x ↔ _
  rw [show rp (targetDir 3)=(0,1) by change rp (0,1)=(0,1); norm_num [rp],
      show rp (targetDir 0)=(1,0) by change rp (1,0)=(1,0); norm_num [rp]]
  constructor
  · rintro ⟨s,t,hs,ht,rfl⟩; simpa [conePoint] using And.intro ht hs
  · rintro ⟨h1,h2⟩; exact ⟨x.2,x.1,h2,h1,by apply Prod.ext <;> simp [conePoint]⟩

lemma target_ray_0 (s : ℝ) : rayPoint (0,0) (targetDir 0) s=(s,0) := by change rayPoint (0,0) (1,0) s=_; simp [rayPoint]
lemma target_ray_1 (s : ℝ) : rayPoint (0,0) (targetDir 1) s=(s,s) := by change rayPoint (0,0) (1,1) s=_; simp [rayPoint]
lemma target_ray_2 (s : ℝ) : rayPoint (0,0) (targetDir 2) s=(s,-s) := by change rayPoint (0,0) (1,-1) s=_; simp [rayPoint]
lemma target_ray_3 (s : ℝ) : rayPoint (0,0) (targetDir 3) s=(0,s) := by change rayPoint (0,0) (0,1) s=_; simp [rayPoint]

lemma origin_not_target (r : Fin 4) : ¬ TargetCone r (0,0) := by
  have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by fin_cases r <;> decide
  rcases hr with rfl|rfl|rfl|rfl <;> simp [target_cone_0,target_cone_1,target_cone_2,target_cone_3]

/-- The only possible positive folded-ray/third-sector incidences in a local
fold. This is derived from the exact real cone interiors, not assumed as an
angular rule. -/
def LocalTacoPair (r k : Fin 4) : Prop := (r=0 ∧ (k=1 ∨ k=2)) ∨ (r=1 ∧ (k=2 ∨ k=3))
instance instLocalTacoPairDec (r k : Fin 4) : Decidable (LocalTacoPair r k) := by unfold LocalTacoPair; infer_instance

theorem target_taco_pair {r k : Fin 4} (h1 : k≠r) (h2 : k≠r+3) {x : P}
    (hr : OnRay (0,0) (targetDir r) x) (hk : TargetCone k x) : LocalTacoPair r k := by
  obtain ⟨s,hs,rfl⟩ := hr
  have hs' : 0<s := by
    by_contra hn
    have he : s=0 := le_antisymm (le_of_not_gt hn) hs
    subst s
    have he : rayPoint (0,0) (targetDir r) 0=(0,0) := by apply Prod.ext <;> simp [rayPoint]
    rw [he] at hk; exact origin_not_target k hk
  have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by fin_cases r <;> decide
  have hk' : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by fin_cases k <;> decide
  rcases hr with rfl|rfl|rfl|rfl <;> rcases hk' with rfl|rfl|rfl|rfl <;>
    first | exact False.elim (h1 rfl) | exact False.elim (h2 rfl) | decide |
      (exfalso; simp only [target_ray_0,target_ray_1,target_ray_2,target_ray_3,target_cone_0,target_cone_1,target_cone_2,target_cone_3,Prod.fst,Prod.snd] at hk; obtain ⟨hA,hB⟩ := hk; linarith)

/-- No two distinct folded rays overlap in positive length; this rules out all
local taco-taco constraints. They may share only their origin. -/
theorem target_rays_intersect_origin {r k : Fin 4} (hne : r≠k) {x : P}
    (hr : OnRay (0,0) (targetDir r) x) (hk : OnRay (0,0) (targetDir k) x) : x=(0,0) := by
  obtain ⟨s,hs,rfl⟩ := hr
  obtain ⟨t,ht,he⟩ := hk
  have hz : s=0 := by
    have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by fin_cases r <;> decide
    have hk : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by fin_cases k <;> decide
    rcases hr with rfl|rfl|rfl|rfl <;> rcases hk with rfl|rfl|rfl|rfl <;>
      first | exact False.elim (hne rfl) |
        (simp only [target_ray_0,target_ray_1,target_ray_2,target_ray_3,Prod.mk.injEq] at he; obtain ⟨h1,h2⟩ := he; linarith)
  rw [hz]; apply Prod.ext <;> simp [rayPoint]

/-- The rank is reversed for the mirror-image local frame. Both choices obey
the same original M/V labels relative to the front normal. -/
def physicalRank (p r : Fin 4) : ℕ := if ccw p then templateRank r else 3-templateRank r
lemma physical_rank_inj (p : Fin 4) : Function.Injective (physicalRank p) := by
  have h : ∀ r k : Fin 4, physicalRank p r=physicalRank p k → r=k := by
    fin_cases p <;> decide
  exact h

lemma physical_det_positive (p i r : Fin 4) : (localMap p i r).det>0 ↔ ((r=0 ∨ r=2) ↔ ccw p=true) := by
  rw [localMap_det]
  by_cases hr : r=0 ∨ r=2 <;> by_cases hp : ccw p=true <;> norm_num [hr,hp]

lemma local_physical_mv (p i r : Fin 4) :
  (physicalRank p r>physicalRank p (r+3)) ↔ (((localMap p i r).det>0) ↔ (crease (rayEdge p i r)).full.mv=MV.M) := by
  rw [physical_det_positive,(exact_rays p i r).2.2.1]
  fin_cases p <;> fin_cases r <;> decide

lemma local_physical_opposite (p i r : Fin 4) : (localMap p i (r+3)).det= -(localMap p i r).det := by
  rw [localMap_det,localMap_det]
  have he : (r+3=0 ∨ r+3=2) ↔ ¬(r=0 ∨ r=2) := by fin_cases r <;> decide
  by_cases hr : r=0 ∨ r=2
  · have hn : ¬(r+3=0 ∨ r+3=2) := fun h=>he.mp h hr
    by_cases hp : ccw p=true <;> norm_num [hr,hn,hp]
  · have hn : r+3=0 ∨ r+3=2 := he.mpr hr
    by_cases hp : ccw p=true <;> norm_num [hr,hn,hp]


lemma local_taco_rank (p : Fin 4) : ∀ r k : Fin 4, LocalTacoPair r k →
    (physicalRank p r>physicalRank p k ↔ physicalRank p (r+3)>physicalRank p k) := by
  fin_cases p <;> decide

/-- Taco-tortilla for the actual Euclidean local images; all relevant overlaps
satisfy it, even before restriction to a small neighborhood. -/
theorem physical_taco (p r k : Fin 4) (h1 : k≠r) (h2 : k≠r+3) {x : P}
    (hr : OnRay (0,0) (targetDir r) x) (hk : TargetCone k x) :
    (physicalRank p r>physicalRank p k ↔ physicalRank p (r+3)>physicalRank p k) :=
  local_taco_rank p r k (target_taco_pair h1 h2 hr hk)

end SquareTwist
