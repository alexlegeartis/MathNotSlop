import Angular
namespace Spiral
open Set TopologicalSpace
noncomputable section

/-- Every arc containing a circular support must be at least as long as
the separation of any two points in that support. -/
theorem enclosed_dist {E : NonemptyCompacts Circle} {u v : ℝ} (huv : u≤v)
    (h : (E:Set Circle)⊆segment ang ang_cont u v) {x y : Circle} (hx : x∈E) (hy : y∈E) :
    dist x y≤v-u := by
  obtain ⟨a,ha,rfl⟩ := (segment_mem_interval huv).mp (h hx)
  obtain ⟨b,hb,rfl⟩ := (segment_mem_interval huv).mp (h hy)
  exact (ang_dist_le _ _).trans (abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩)

theorem support_in_extreme_arc (T : NonemptyCompacts ℝ) :
    (liftAngle T:Set Circle)⊆segment ang ang_cont (low T) (high T) := by
  intro z hz
  obtain ⟨t,ht,rfl⟩ := (liftAngle_mem _ _).mp hz
  exact (segment_mem_interval (low_le_high T)).mpr ⟨t,⟨low_le ht,le_high ht⟩,rfl⟩

theorem extreme_dist (T : NonemptyCompacts ℝ) (hw : width T≤1/2) :
    dist (ang (low T)) (ang (high T))=width T := by
  have h : |low T-high T|=width T := by
    rw [abs_of_nonpos (sub_nonpos.mpr (low_le_high _))]
    unfold width
    ring
  rw [ang_dist_eq (h ▸ hw),h]

theorem min_arc_bound {T : NonemptyCompacts ℝ} (hw : width T≤1/2)
    {u v : ℝ} (huv : u≤v) (h : (liftAngle T:Set Circle)⊆segment ang ang_cont u v) :
    width T≤v-u := by
  rw [←extreme_dist T hw]
  exact enclosed_dist huv h ((liftAngle_mem _ _).mpr ⟨low T,low_mem T,rfl⟩)
    ((liftAngle_mem _ _).mpr ⟨high T,high_mem T,rfl⟩)

def enclosedLiftSet (E : NonemptyCompacts Circle) (u v : ℝ) : Set ℝ :=
  Icc u v∩ang ⁻¹' (E:Set Circle)

theorem enclosedLift_image {E : NonemptyCompacts Circle} {u v : ℝ} (huv : u≤v)
    (h : (E:Set Circle)⊆segment ang ang_cont u v) :
    ang '' enclosedLiftSet E u v=(E:Set Circle) := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ht.2
  · intro hz
    obtain ⟨t,ht,he⟩ := (segment_mem_interval huv).mp (h hz)
    exact ⟨t,⟨ht,by change ang t∈E; rwa [he]⟩,he⟩

def enclosedLift (E : NonemptyCompacts Circle) (u v : ℝ) (huv : u≤v)
    (h : (E:Set Circle)⊆segment ang ang_cont u v) : NonemptyCompacts ℝ :=
  ⟨⟨enclosedLiftSet E u v,isCompact_Icc.inter_right (E.isCompact.isClosed.preimage ang_cont)⟩,by
    obtain ⟨z,hz⟩ := E.nonempty
    have H : z∈ang '' enclosedLiftSet E u v := by rw [enclosedLift_image huv h]; exact hz
    obtain ⟨t,ht,_⟩ := H
    exact ⟨t,ht⟩⟩

theorem enclosedLift_angle {E : NonemptyCompacts Circle} {u v : ℝ} (huv : u≤v)
    (h : (E:Set Circle)⊆segment ang ang_cont u v) :
    liftAngle (enclosedLift E u v huv h)=E :=
  NonemptyCompacts.ext (enclosedLift_image huv h)

theorem enclosedLift_width {E : NonemptyCompacts Circle} {u v : ℝ} (huv : u≤v)
    (h : (E:Set Circle)⊆segment ang ang_cont u v) :
    width (enclosedLift E u v huv h)≤v-u := by
  let T := enclosedLift E u v huv h
  have hl : u≤low T := (show low T∈enclosedLiftSet E u v from low_mem T).1.1
  have hh : high T≤v := (show high T∈enclosedLiftSet E u v from high_mem T).1.2
  unfold width
  linarith

theorem arc_integer_translate {u v : ℝ} (huv : u≤v) (k : ℤ) :
    segment ang ang_cont (u+(k:ℝ)) (v+(k:ℝ))=segment ang ang_cont u v := by
  apply NonemptyCompacts.ext
  ext z
  change z∈segment ang ang_cont (u+(k:ℝ)) (v+(k:ℝ)) ↔ z∈segment ang ang_cont u v
  rw [segment_mem_interval (by linarith),segment_mem_interval huv]
  constructor
  · rintro ⟨t,ht,rfl⟩
    refine ⟨t-(k:ℝ),⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
    have H := ang_add_int (t-(k:ℝ)) k
    rw [show t-(k:ℝ)+(k:ℝ)=t by ring] at H
    exact H.symm
  · rintro ⟨t,ht,rfl⟩
    exact ⟨t+(k:ℝ),⟨by linarith [ht.1],by linarith [ht.2]⟩,ang_add_int _ _⟩

/-- Any arc of the shortest length is exactly the same circular arc,
not a different choice of a wrapping cut. -/
theorem min_arc_unique {T : NonemptyCompacts ℝ} (hw : width T<1/2)
    {u v : ℝ} (huv : u≤v) (h : (liftAngle T:Set Circle)⊆segment ang ang_cont u v)
    (hLen : v-u=width T) :
    segment ang ang_cont u v=segment ang ang_cont (low T) (high T) := by
  let U := enclosedLift (liftAngle T) u v huv h
  have hA : liftAngle U=liftAngle T := enclosedLift_angle huv h
  have hwU : width U≤v-u := enclosedLift_width huv h
  have hsum : width U+width T<1 := by linarith
  obtain ⟨k,H,H'⟩ := same_lifts_shift hA hsum
  have hE := extrema_shift H H'
  have hwidth : width U=width T := by unfold width; linarith [hE.1,hE.2]
  have hlo : u≤low U := (show low U∈enclosedLiftSet (liftAngle T) u v from low_mem U).1.1
  have hhi : high U≤v := (show high U∈enclosedLiftSet (liftAngle T) u v from high_mem U).1.2
  have he1 : u=low T+(k:ℝ) := by unfold width at hwidth hLen; linarith [hE.1,hE.2]
  have he2 : v=high T+(k:ℝ) := by unfold width at hwidth hLen; linarith [hE.1,hE.2]
  rw [he1,he2,arc_integer_translate (low_le_high T)]

def centerLift (E : AngularDomain) : NonemptyCompacts ℝ :=
  lifted E.val (Classical.choose E.property) (Classical.choose_spec E.property)
def shortestArc (E : AngularDomain) : NonemptyCompacts Circle :=
  segment ang ang_cont (low (centerLift E)) (high (centerLift E))

/-- Full source angular-center lemma: unique shortest enclosing circular
arc, rigorous length bounds, and its unique real midpoint representative. -/
theorem shortest_arc_spec (E : AngularDomain) :
    (E.val:Set Circle)⊆shortestArc E ∧
    0<width (centerLift E) ∧ width (centerLift E)≤ell+2*eta ∧
    center E=(low (centerLift E)+high (centerLift E))/2 ∧
    ∀ u v : ℝ, u≤v → (E.val:Set Circle)⊆segment ang ang_cont u v →
      width (centerLift E)≤v-u ∧
      (v-u=width (centerLift E) → segment ang ang_cont u v=shortestArc E) := by
  have hfit := Classical.choose_spec E.property
  have hA : liftAngle (centerLift E)=E.val := lifted_angle _ _ _
  have hw : width (centerLift E)≤ell+2*eta := lifted_width hfit
  have hlt : width (centerLift E)<1/2 := hw.trans_lt (by norm_num [ell,eta])
  have hex := lifted_extrema hfit
  have hL := abs_le.mp hex.1
  have hH := abs_le.mp hex.2
  have hp : 0<width (centerLift E) := by
    unfold centerLift width
    norm_num [ell,eta] at hL hH
    linarith [hL.2,hH.1]
  refine ⟨?_,hp,hw,?_,?_⟩
  · rw [←hA]; exact support_in_extreme_arc _
  · unfold center centerLift mid; ring
  · intro u v huv h
    rw [←hA] at h
    exact ⟨min_arc_bound hlt.le huv h,
      fun hLen => min_arc_unique hlt huv h hLen⟩

theorem center_representative_unique (E : AngularDomain) {u : ℝ}
    (hu : u∈Ioo (0:ℝ) 1) (he : ang u=ang (center E)) : u=center E := by
  obtain ⟨k,hk⟩ := ang_eq_shift he
  have H := center_range E
  have h0 : 0<center E := by norm_num [ell,eta] at H; linarith [H.1]
  have h1 : center E<1 := by norm_num [ell,eta] at H; linarith [H.2]
  have hk0 : k=0 := by
    rcases lt_trichotomy k 0 with hl|he|hg
    · have hh : (k:ℝ)≤ -1 := by exact_mod_cast (show k≤-1 by omega)
      linarith [hu.1]
    · exact he
    · have hh : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
      linarith [hu.2]
  simpa [hk0] using hk

#print axioms shortest_arc_spec
#print axioms center_representative_unique
end
end Spiral
