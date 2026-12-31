import LocalFrame

namespace SquareTwist

abbrev BaseCone (r : Fin 4) (x : P) := OpenCone (0,0) (rp (baseDir r)) (rp (baseDir (r+1))) x
abbrev ActualCone (p i r : Fin 4) (x : P) :=
  OpenCone (rp (diamondVertex p i)) (rp (rayDir p i r)) (rp (rayDir p i (r+1))) x
abbrev TargetCone (r : Fin 4) (x : P) := OpenCone (0,0) (rp (targetDir r)) (rp (targetDir (r+1))) x

lemma base_cone_0 (x : P) : BaseCone 0 x ↔ x.1<0 ∧ 0<x.1+x.2 := by
  change OpenCone (0,0) (rp (baseDir 0)) (rp (baseDir 1)) x ↔ _
  rw [show rp (baseDir 0)=(0,1) by change rp (0,1)=(0,1); norm_num [rp],
      show rp (baseDir 1)=(-1,1) by change rp (-1,1)=(-1,1); norm_num [rp]]
  constructor
  · rintro ⟨s,t,hs,ht,rfl⟩; simp [conePoint]; exact ⟨by linarith,by linarith⟩
  · rintro ⟨h1,h2⟩
    refine ⟨x.1+x.2,-x.1,h2,by linarith,Prod.ext ?_ ?_⟩ <;> simp [conePoint] <;> ring
lemma base_cone_1 (x : P) : BaseCone 1 x ↔ x.1<x.2 ∧ x.2< -x.1 := by
  change OpenCone (0,0) (rp (baseDir 1)) (rp (baseDir 2)) x ↔ _
  rw [show rp (baseDir 1)=(-1,1) by change rp (-1,1)=(-1,1); norm_num [rp],
      show rp (baseDir 2)=(-1,-1) by change rp (-1,-1)=(-1,-1); norm_num [rp]]
  constructor
  · rintro ⟨s,t,hs,ht,rfl⟩; simp [conePoint]; exact ⟨by linarith,by linarith⟩
  · rintro ⟨h1,h2⟩
    refine ⟨(x.2-x.1)/2,(-x.1-x.2)/2,by linarith,by linarith,Prod.ext ?_ ?_⟩ <;> simp [conePoint] <;> ring
lemma base_cone_2 (x : P) : BaseCone 2 x ↔ x.2<0 ∧ x.2<x.1 := by
  change OpenCone (0,0) (rp (baseDir 2)) (rp (baseDir 3)) x ↔ _
  rw [show rp (baseDir 2)=(-1,-1) by change rp (-1,-1)=(-1,-1); norm_num [rp],
      show rp (baseDir 3)=(1,0) by change rp (1,0)=(1,0); norm_num [rp]]
  constructor
  · rintro ⟨s,t,hs,ht,rfl⟩; simp [conePoint]; exact ⟨by linarith,by linarith⟩
  · rintro ⟨h1,h2⟩
    refine ⟨-x.2,x.1-x.2,by linarith,by linarith,Prod.ext ?_ ?_⟩ <;> simp [conePoint] <;> ring
lemma base_cone_3 (x : P) : BaseCone 3 x ↔ 0<x.1 ∧ 0<x.2 := by
  change OpenCone (0,0) (rp (baseDir 3)) (rp (baseDir 0)) x ↔ _
  rw [show rp (baseDir 3)=(1,0) by change rp (1,0)=(1,0); norm_num [rp],
      show rp (baseDir 0)=(0,1) by change rp (0,1)=(0,1); norm_num [rp]]
  constructor
  · rintro ⟨s,t,hs,ht,rfl⟩; simpa [conePoint] using And.intro hs ht
  · rintro ⟨h1,h2⟩; exact ⟨x.1,x.2,h1,h2,by apply Prod.ext <;> simp [conePoint]⟩

lemma canonical_ray_0 {x : P} (hx : x.1=0) (hy : 0≤x.2) : OnRay (0,0) (baseDir 0) x := by
  refine ⟨x.2,hy,?_⟩; change x=rayPoint (0,0) (0,1) x.2; apply Prod.ext <;> simp [rayPoint,hx]
lemma canonical_ray_1 {x : P} (hx : x.1≤0) (hy : x.2= -x.1) : OnRay (0,0) (baseDir 1) x := by
  refine ⟨-x.1,by linarith,?_⟩; change x=rayPoint (0,0) (-1,1) (-x.1); apply Prod.ext <;> simp [rayPoint,hy]
lemma canonical_ray_2 {x : P} (hx : x.1≤0) (hy : x.2=x.1) : OnRay (0,0) (baseDir 2) x := by
  refine ⟨-x.1,by linarith,?_⟩; change x=rayPoint (0,0) (-1,-1) (-x.1); apply Prod.ext <;> simp [rayPoint,hy]
lemma canonical_ray_3 {x : P} (hx : 0≤x.1) (hy : x.2=0) : OnRay (0,0) (baseDir 3) x := by
  refine ⟨x.1,hx,?_⟩; change x=rayPoint (0,0) (1,0) x.1; apply Prod.ext <;> simp [rayPoint,hy]

/-- The four actual canonical open sectors and their bounding rays cover the
entire plane, including their common vertex. -/
theorem base_cone_cover (x : P) : (∃ r : Fin 4, BaseCone r x) ∨ ∃ r : Fin 4,OnRay (0,0) (baseDir r) x := by
  rcases lt_trichotomy x.1 0 with hx|hx|hx
  · rcases lt_trichotomy x.2 (-x.1) with hy|hy|hy
    · rcases lt_trichotomy x.2 x.1 with h|h|h
      · exact Or.inl ⟨2,(base_cone_2 _).mpr ⟨by linarith,h⟩⟩
      · exact Or.inr ⟨2,canonical_ray_2 hx.le h⟩
      · exact Or.inl ⟨1,(base_cone_1 _).mpr ⟨h,hy⟩⟩
    · exact Or.inr ⟨1,canonical_ray_1 hx.le hy⟩
    · exact Or.inl ⟨0,(base_cone_0 _).mpr ⟨hx,by linarith⟩⟩
  · by_cases hy : 0≤x.2
    · exact Or.inr ⟨0,canonical_ray_0 hx hy⟩
    · exact Or.inl ⟨2,(base_cone_2 _).mpr ⟨lt_of_not_ge hy,by linarith⟩⟩
  · rcases lt_trichotomy x.2 0 with hy|hy|hy
    · exact Or.inl ⟨2,(base_cone_2 _).mpr ⟨hy,by linarith⟩⟩
    · exact Or.inr ⟨3,canonical_ray_3 hx.le hy⟩
    · exact Or.inl ⟨3,(base_cone_3 _).mpr ⟨hx,hy⟩⟩

lemma base_cone_disjoint {r k : Fin 4} (hne : r≠k) {x : P} (hr : BaseCone r x) (hk : BaseCone k x) : False := by
  have hr' : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by fin_cases r <;> decide
  have hk' : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by fin_cases k <;> decide
  rcases hr' with rfl|rfl|rfl|rfl <;> rcases hk' with rfl|rfl|rfl|rfl <;>
    first | exact hne rfl | (simp only [base_cone_0,base_cone_1,base_cone_2,base_cone_3] at hr hk; obtain ⟨h1,h2⟩ := hr; obtain ⟨h3,h4⟩ := hk; linarith)


lemma frame_cone_iff (p i r : Fin 4) (x : P) : ActualCone p i r x ↔ BaseCone r ((frame p i).eval x) := by
  constructor
  · rintro ⟨s,t,hs,ht,rfl⟩
    exact ⟨s,t,hs,ht,frame_cone p i r s t⟩
  · rintro ⟨s,t,hs,ht,hx⟩
    refine ⟨s,t,hs,ht,(frame_rigid p i).eval_injective ?_⟩
    rw [frame_cone,hx]

lemma frame_ray (p i r : Fin 4) (s : ℝ) :
    (frame p i).eval (rayPoint (diamondVertex p i) (rayDir p i r) s)=rayPoint (0,0) (baseDir r) s := by
  have h := frame_cone p i r s 0; simpa [conePoint,rayPoint,rp] using h

lemma frame_ray_iff (p i r : Fin 4) (x : P) : OnRay (diamondVertex p i) (rayDir p i r) x ↔
    OnRay (0,0) (baseDir r) ((frame p i).eval x) := by
  constructor
  · rintro ⟨s,hs,rfl⟩; exact ⟨s,hs,frame_ray p i r s⟩
  · rintro ⟨s,hs,hx⟩; refine ⟨s,hs,(frame_rigid p i).eval_injective ?_⟩; rw [frame_ray,hx]

/-- All sectors around every actual vertex, not merely a formal cyclic angle list. -/
theorem actual_cone_cover (p i : Fin 4) (x : P) : (∃ r : Fin 4, ActualCone p i r x) ∨
    ∃ r : Fin 4,OnRay (diamondVertex p i) (rayDir p i r) x := by
  rcases base_cone_cover ((frame p i).eval x) with ⟨r,hr⟩|⟨r,hr⟩
  · exact Or.inl ⟨r,(frame_cone_iff p i r x).mpr hr⟩
  · exact Or.inr ⟨r,(frame_ray_iff p i r x).mpr hr⟩

lemma actual_cone_disjoint (p i : Fin 4) {r k : Fin 4} (hne : r≠k) {x : P}
    (hr : ActualCone p i r x) (hk : ActualCone p i k x) : False :=
  base_cone_disjoint hne ((frame_cone_iff p i r x).mp hr) ((frame_cone_iff p i k x).mp hk)

/-- The actual image of each whole local open sector is the corresponding
explicit target cone; restrictions to a small neighborhood preserve this inclusion. -/
theorem local_target_image (p i r : Fin 4) (x : P) :
    (∃ y,ActualCone p i r y ∧ (localMap p i r).eval y=x) ↔ TargetCone r x := by
  constructor
  · rintro ⟨y,⟨s,t,hs,ht,rfl⟩,rfl⟩
    exact ⟨s,t,hs,ht,localMap_cone p i r s t⟩
  · rintro ⟨s,t,hs,ht,rfl⟩
    exact ⟨_,⟨s,t,hs,ht,rfl⟩,localMap_cone p i r s t⟩

end SquareTwist
