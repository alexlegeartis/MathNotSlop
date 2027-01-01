import SourceWinding
namespace Spiral
open Set TopologicalSpace
noncomputable section

/-- The exact source polar sets, written as complex exponential images.
The parameter is in turns, t=2*pi*u. -/
def planeCircle (s : Bool) (r : ℝ) : Set ℂ :=
  range (fun u : ℝ => ((if s then 4-r else r):ℂ)*Complex.exp ((↑(2*Real.pi*u):ℂ)*Complex.I))
def planeOut (s : Bool) : Set ℂ :=
  (fun u : ℝ => ((if s then 3-c/u else 1+c/u):ℂ)*Complex.exp ((↑(2*Real.pi*u):ℂ)*Complex.I)) '' Ici 1
def planeIn (s : Bool) : Set ℂ :=
  (fun u : ℝ => ((if s then 3+c/u else 1-c/u):ℂ)*Complex.exp ((↑(2*Real.pi*u):ℂ)*Complex.I)) '' Ici 1
def planeJoin : Set ℂ :=
  (fun u : ℝ => ((3-c+(2*c-2)*u:ℝ):ℂ)*Complex.exp ((↑(2*Real.pi*u):ℂ)*Complex.I)) '' Icc 0 1
def planeSide (s : Bool) : Set ℂ :=
  planeCircle s 1∪(⋃ m : ℕ,planeCircle s (1+c/((m:ℝ)+1)))∪planeOut s∪planeIn s

theorem ring_plane (s : Bool) (r : ℝ) : polar '' ringSet s r=planeCircle s r := by
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨u,hu⟩ := QuotientAddGroup.mk_surjective p.2
    refine ⟨u,?_⟩
    change ((if s then 4-r else r):ℂ)*Complex.exp ((↑(2*Real.pi*u):ℂ)*Complex.I)=polar p
    rw [←polar_circle_formula]
    congr 1
    change rad s p=r at hp
    change embed s r (ang u)=p
    rw [←hp,show ang u=p.2 from hu]
    exact embed_rad _ _
  · rintro ⟨u,rfl⟩
    exact ⟨circleCurve s r u,rad_embed _ _ _,polar_circle_formula _ _ _⟩

theorem out_plane (s : Bool) : polar '' outerSet s=planeOut s := by
  ext z
  constructor
  · rintro ⟨p,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨u,hu,(polar_out_formula s hu).symm⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨outCurve s u,⟨u,hu,rfl⟩,polar_out_formula s hu⟩
theorem in_plane (s : Bool) : polar '' innerSet s=planeIn s := by
  ext z
  constructor
  · rintro ⟨p,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨u,hu,(polar_in_formula s hu).symm⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨inCurve s u,⟨u,hu,rfl⟩,polar_in_formula s hu⟩

theorem side_plane (s : Bool) : polar '' baseSide s=planeSide s := by
  rw [side_eq]
  simp only [image_union,rings,image_iUnion,ring_plane,out_plane,in_plane,planeSide]
  congr 3
  ext z
  simp only [mem_iUnion]
  constructor <;> rintro ⟨m,hm⟩ <;> refine ⟨m,?_⟩
  · rw [←offset_of_ge (show (1:ℝ)≤(m:ℝ)+1 by exact_mod_cast (show 1≤m+1 by omega))]
    exact hm
  · rw [offset_of_ge (show (1:ℝ)≤(m:ℝ)+1 by exact_mod_cast (show 1≤m+1 by omega))]
    exact hm

theorem exact_plane_set : planeX=planeSide false∪planeSide true∪planeJoin := by
  unfold planeX X
  simp only [image_union,side_plane,planeJoin,image_image,Function.comp_def,polar_bridge_formula]

theorem Kside_closure (s : Bool) : closure (raw s)=Kside s := by
  exact subset_antisymm (closure_minimal subset_union_left (Kside_closed s))
    (union_subset subset_closure (Mset_subset_closure s))

theorem K_ring_iff (s : Bool) (A : H) :
    A∈K ∧ (A:Set P)⊆ringSet s 1 ↔ A∈Mset s := by
  constructor
  · rintro ⟨h,hr⟩
    exact K_ring_exact h hr
  · rintro ⟨a,ha,rfl⟩
    exact ⟨Mset_subset_K s ⟨a,ha,rfl⟩,fun _ hp => M_rad hp⟩

theorem Mset_nondegenerate (s : Bool) : ∃ A∈Mset s, ∃ B∈Mset s, A≠B := by
  refine ⟨MArc s 0,⟨0,param0,rfl⟩,MArc s (1/2),⟨1/2,by norm_num [Param,ell],rfl⟩,?_⟩
  intro he
  have hp : circleCurve s 1 0∈MArc s 0 := segment_start _ _ _ _
  rw [he] at hp
  obtain ⟨u,hu,hp'⟩ := (segment_mem_interval (show (1/2:ℝ)≤1/2+ell by norm_num [ell])).mp hp
  have h := congrArg Prod.snd hp'
  change ang u=ang 0 at h
  obtain ⟨k,hk⟩ := ang_eq_shift h
  have h1 : (0:ℤ)<k := by
    have H : 0<(k:ℝ) := by linarith [hu.1]
    exact_mod_cast H
  have h2 : k<1 := by
    have H : (k:ℝ)<1 := by norm_num [ell] at hu; linarith [hu.2]
    exact_mod_cast H
  omega

theorem link_start_intersection (s : Bool) (m : ℕ) :
    (AArc s m 0:Set P)∩BArc s m 0={ringF s m 0} := by
  ext p
  constructor
  · rintro ⟨hp,hq⟩
    obtain ⟨u,hu,rfl⟩ := (segment_mem_interval (show (0:ℝ)≤0+ell by norm_num [ell])).mp hq
    have H := A_rad hp
    simp only [outTurn,outCurve,rad_embed] at H
    have hm0 : 0≤(m:ℝ) := by positivity
    have hu1 : 1≤u+(m:ℝ)+1 := by linarith [hu.1]
    have hm1 : 1≤(m:ℝ)+1 := by linarith
    have H' : radiusOffset (u+((m:ℝ)+1))=radiusOffset ((m:ℝ)+1) := by linarith
    rw [offset_of_ge (by linarith : 1≤u+((m:ℝ)+1)),offset_of_ge hm1] at H'
    have he : u=0 := by
      field_simp [ne_of_gt (by linarith : 0<u+((m:ℝ)+1)),ne_of_gt (by linarith : 0<(m:ℝ)+1)] at H'
      nlinarith [c_pos]
    subst u
    exact mem_singleton_iff.mpr (link_start s m).symm
  · rintro (rfl : p=ringF s m 0)
    refine ⟨segment_start _ _ _ _,?_⟩
    rw [link_start]
    exact segment_start _ _ _ _

theorem link_end_intersection (s : Bool) (m : ℕ) :
    (BArc s m (1-ell):Set P)∩AArc s (m+1) (1-ell)={outTurn s m 1} := by
  ext p
  constructor
  · rintro ⟨hp,hq⟩
    obtain ⟨u,hu,rfl⟩ := (segment_mem_interval (show (1-ell:ℝ)≤1-ell+ell by norm_num [ell])).mp hp
    have H := A_rad hq
    simp only [outTurn,outCurve,rad_embed] at H
    have hm0 : 0≤(m:ℝ) := by positivity
    have hu1 : 1≤u+((m:ℝ)+1) := by norm_num [ell] at hu; linarith [hu.1]
    have hm1 : 1≤((m+1:ℕ):ℝ)+1 := by push_cast; linarith
    have H' : radiusOffset (u+((m:ℝ)+1))=radiusOffset (((m+1:ℕ):ℝ)+1) := by linarith
    rw [offset_of_ge hu1,offset_of_ge hm1] at H'
    push_cast at H'
    have he : u=1 := by
      field_simp [ne_of_gt (by linarith : 0<u+((m:ℝ)+1)),ne_of_gt (by linarith : 0<(m:ℝ)+1+1)] at H'
      nlinarith [c_pos]
    subst u
    exact mem_singleton _
  · rintro (rfl : p=outTurn s m 1)
    have h := (segment_endB s m).symm
    have h' := (segment_endA s m).symm
    exact ⟨by rw [h]; exact segment_start _ _ _ _,by rw [link_end,h']; exact segment_start _ _ _ _⟩

theorem bridge_interior_disjoint (u : ℝ) (hu : u∈Ioo (0:ℝ) 1) :
    bridge u∉baseSide false ∧ bridge u∉baseSide true := by
  constructor <;> intro h
  · have H := base_bounds h
    change 1-c≤(bridge u).1 ∧ (bridge u).1≤1+c at H
    simp only [bridge] at H
    nlinarith [H.2,c_lt,hu.2]
  · have H := base_bounds h
    change 1-c≤4-(bridge u).1 ∧ 4-(bridge u).1≤1+c at H
    simp only [bridge] at H
    nlinarith [H.2,c_lt,hu.1]

theorem angleImage_dist_le (A B : H) : dist (angleImage A) (angleImage B)≤dist A B := by
  by_contra h
  let r := (dist (angleImage A) (angleImage B)+dist A B)/2
  have hr : 0≤r := by dsimp [r]; positivity
  have hd : dist A B<r := by dsimp [r]; linarith [lt_of_not_ge h]
  have H : dist (angleImage A) (angleImage B)≤r := by
    apply nc_dist_le hr
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := (angleImage_mem _ _).mp hz
      obtain ⟨q,hq,hpq⟩ := nc_near hp hd
      exact ⟨q.2,(angleImage_mem _ _).mpr ⟨q,hq,rfl⟩,
        (le_max_right (dist p.1 q.1) (dist p.2 q.2)).trans (by simpa [Prod.dist_eq] using hpq.le)⟩
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := (angleImage_mem _ _).mp hz
      obtain ⟨q,hq,hpq⟩ := nc_near hp (by rwa [dist_comm])
      exact ⟨q.2,(angleImage_mem _ _).mpr ⟨q,hq,rfl⟩,
        (le_max_right (dist p.1 q.1) (dist p.2 q.2)).trans (by simpa [Prod.dist_eq] using hpq.le)⟩
  dsimp [r] at H
  linarith [lt_of_not_ge h]

theorem Iset_into_Vdelta (s : Bool) {δ : ℝ} (hδ : 0<δ) :
    ∃ N : ℕ, ∀ m≥N, Iset s m⊆Vdelta δ := by
  obtain ⟨N,hN⟩ := offset_small hδ
  refine ⟨N,?_⟩
  intro m hm A hA
  obtain ⟨a,ha,rfl⟩ := hA
  exact ⟨MArc s a,Mset_subset_K s ⟨a,ha,rfl⟩,(IArc_near s m ha).trans_lt (hN m hm)⟩

theorem BArc_strict_rad {s : Bool} {m : ℕ} {a : ℝ} {p : P} (hp : p∈BArc s m a) :
    1<rad s p := by
  obtain ⟨u,hu,rfl⟩ := (segment_mem _ _ _ _ _).mp hp
  simp only [outTurn,outCurve,rad_embed]
  linarith [offset_pos (a+(a+ell-a)*u+(m+1))]

theorem stage_strict_rad {s : Bool} {m : ℕ} {A : H} (h : A∈stage s m) {p : P} (hp : p∈A) :
    1<rad s p := by
  rcases h with ((((h|h)|h)|h)|h)
  · obtain ⟨a,ha,rfl⟩ := h
    rw [A_rad hp]; linarith [offset_pos (m+1)]
  · rcases (startLink_structure h).1 hp with h1|h1
    · rw [A_rad h1]; linarith [offset_pos (m+1)]
    · exact BArc_strict_rad h1
  · obtain ⟨a,ha,rfl⟩ := h
    exact BArc_strict_rad hp
  · rcases (endLink_structure h).1 hp with h1|h1
    · exact BArc_strict_rad h1
    · rw [A_rad h1]; linarith [offset_pos ((m+1:ℕ)+1)]
  · obtain ⟨a,ha,rfl⟩ := h
    rw [A_rad hp]; linarith [offset_pos ((m+1:ℕ)+1)]

theorem raw_disjoint_Mset (s : Bool) : Disjoint (raw s) (Mset s) := by
  apply Set.disjoint_left.mpr
  intro A hA hM
  obtain ⟨m,hm⟩ := mem_iUnion.mp hA
  obtain ⟨a,ha,rfl⟩ := hM
  obtain ⟨p,hp⟩ := (MArc s a).nonempty
  linarith [stage_strict_rad hm hp,M_rad hp]

theorem closure_adds_exactly_M (s : Bool) : closure (raw s) \ raw s=Mset s := by
  rw [Kside_closure]
  ext A
  constructor
  · rintro ⟨h1,h2⟩
    exact h1.resolve_left h2
  · intro h
    exact ⟨Or.inr h,fun h' => Set.disjoint_left.mp (raw_disjoint_Mset s) h' h⟩

theorem A_near_M (s : Bool) (m : ℕ) (a : ℝ) :
    dist (AArc s m a) (MArc s a)≤radiusOffset (m+1) := by
  apply sameAngle_near_M (offset_pos _).le (A_angle _ _ _)
  intro p hp
  rw [A_rad hp]
  simp [abs_of_nonneg (offset_pos _).le]
theorem B_near_M (s : Bool) (m : ℕ) {a : ℝ} (ha : 0≤a) :
    dist (BArc s m a) (MArc s a)≤radiusOffset (m+1) := by
  apply sameAngle_near_M (offset_pos _).le (B_angle _ _ _)
  intro p hp
  have H := B_rad ha hp
  exact abs_le.mpr ⟨by linarith [H.1,offset_pos (m+1)],by linarith [H.2]⟩

theorem startLink_near_M {s : Bool} {m : ℕ} {A : H} (h : A∈startLink s m) :
    dist A (MArc s 0)≤radiusOffset (m+1) := by
  have H := startLink_structure h
  apply sameAngle_near_M (offset_pos _).le (angle_eq_of_between H.1 H.2 (A_angle _ _ _) (B_angle _ _ _))
  intro p hp
  rcases H.1 hp with h1|h1
  · rw [A_rad h1]; simp [abs_of_nonneg (offset_pos _).le]
  · have H := B_rad le_rfl h1
    exact abs_le.mpr ⟨by linarith [H.1,offset_pos (m+1)],by linarith [H.2]⟩
theorem endLink_near_M {s : Bool} {m : ℕ} {A : H} (h : A∈endLink s m) :
    dist A (MArc s (1-ell))≤radiusOffset (m+1) := by
  have H := endLink_structure h
  apply sameAngle_near_M (offset_pos _).le (angle_eq_of_between H.1 H.2 (B_angle _ _ _) (A_angle _ _ _))
  intro p hp
  rcases H.1 hp with h1|h1
  · have H := B_rad (by norm_num [ell]) h1
    exact abs_le.mpr ⟨by linarith [H.1,offset_pos (m+1)],by linarith [H.2]⟩
  · rw [A_rad h1,show 1+radiusOffset ((m+1:ℕ)+1)-1=radiusOffset ((m+1:ℕ)+1) by ring,
      abs_of_nonneg (offset_pos _).le]
    exact offset_mono (by push_cast; linarith)

#print axioms exact_plane_set
#print axioms Kside_closure
#print axioms K_ring_iff
#print axioms link_start_intersection
#print axioms link_end_intersection
#print axioms angleImage_dist_le
end
end Spiral
