import Plane
namespace Spiral
open Set TopologicalSpace Filter
open scoped Topology
noncomputable section

def Fit (E : NonemptyCompacts Circle) (a : ℝ) : Prop :=
  a∈Param ∧ dist E (circularArc a)<eta
abbrev AngularDomain := {E : NonemptyCompacts Circle // ∃ a, Fit E a}

theorem ang_eq_shift {x y : ℝ} (h : ang x=ang y) : ∃ k : ℤ, x=y+(k:ℝ) := by
  have H := congrArg circleExp h
  change unitExp x=unitExp y at H
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp H
  have hI := congrArg Complex.im hk
  simp [Complex.mul_im] at hI
  have he : (2*Real.pi)*(x-y-(k:ℝ))=0 := by linarith
  have hpi : (2*Real.pi)≠0 := by positivity [Real.pi_pos]
  exact ⟨k,by linarith [(mul_eq_zero.mp he).resolve_left hpi]⟩

def liftSet (E : NonemptyCompacts Circle) (a : ℝ) : Set ℝ :=
  Icc (a-eta) (a+ell+eta)∩ang ⁻¹' (E:Set Circle)

theorem liftSet_compact (E : NonemptyCompacts Circle) (a : ℝ) : IsCompact (liftSet E a) :=
  isCompact_Icc.inter_right (E.isCompact.isClosed.preimage ang_cont)

theorem lift_exists {E : NonemptyCompacts Circle} {a : ℝ} (h : Fit E a)
    {z : Circle} (hz : z∈E) : ∃ t∈liftSet E a, ang t=z := by
  obtain ⟨w,hw,hd⟩ := nc_near hz h.2
  obtain ⟨y,hy,rfl⟩ := (segment_mem_interval (show a≤a+ell by norm_num [ell])).mp hw
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨k,hk⟩ := ang_near_lift hd
  have hh := abs_lt.mp hk
  let t := x-(k:ℝ)
  have ht : ang t=ang x := by
    have H := ang_add_int t k
    have he : t+(k:ℝ)=x := by dsimp [t]; ring
    rw [he] at H
    exact H.symm
  exact ⟨t,⟨⟨by dsimp [t]; linarith [hy.1,hh.1],by dsimp [t]; linarith [hy.2,hh.2]⟩,by change ang t∈E; rw [ht]; exact hz⟩,ht⟩

def lifted (E : NonemptyCompacts Circle) (a : ℝ) (h : Fit E a) : NonemptyCompacts ℝ :=
  ⟨⟨liftSet E a,liftSet_compact E a⟩,by
    obtain ⟨z,hz⟩ := E.nonempty
    obtain ⟨t,ht,_⟩ := lift_exists h hz
    exact ⟨t,ht⟩⟩

theorem lifted_angle (E : NonemptyCompacts Circle) (a : ℝ) (h : Fit E a) :
    liftAngle (lifted E a h)=E := by
  apply NonemptyCompacts.ext
  ext z
  change z∈liftAngle (lifted E a h) ↔ z∈E
  rw [liftAngle_mem]
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ht.2
  · intro hz
    exact lift_exists h hz

theorem lifted_bounds {E : NonemptyCompacts Circle} {a : ℝ} (h : Fit E a)
    {x : ℝ} (hx : x∈lifted E a h) : a-eta≤x ∧ x≤a+ell+eta := hx.1

theorem lifted_width {E : NonemptyCompacts Circle} {a : ℝ} (h : Fit E a) :
    width (lifted E a h)≤ell+2*eta := by
  unfold width
  have H1 := (lifted_bounds h (low_mem _)).1
  have H2 := (lifted_bounds h (high_mem _)).2
  linarith

theorem lifted_extrema {E : NonemptyCompacts Circle} {a : ℝ} (h : Fit E a) :
    |low (lifted E a h)-a|≤eta ∧ |high (lifted E a h)-(a+ell)|≤eta := by
  let T := lifted E a h
  have hfit : dist (liftAngle T) (circularArc a)<eta := by rw [lifted_angle]; exact h.2
  have hw : width T≤1/2 := (lifted_width h).trans (by norm_num [ell,eta])
  obtain ⟨k,H,hlo,hhi⟩ := fit_single_winding hfit hw
  obtain ⟨t,ht⟩ := T.nonempty
  have H' := lifted_bounds h ht
  have H'' := H t ht
  have he : k=0 := by
    rcases lt_trichotomy k 0 with hl|he|hg
    · have hh : (k:ℝ)≤ -1 := by exact_mod_cast (show k≤-1 by omega)
      norm_num [ell,eta] at H' H''
      linarith [H'.1,H''.2]
    · exact he
    · have hh : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
      norm_num [ell,eta] at H' H''
      linarith [H'.2,H''.1]
  subst k
  simpa using And.intro hlo hhi

theorem lifted_mid_bounds {E : NonemptyCompacts Circle} {a : ℝ} (h : Fit E a) :
    a+ell/2-eta≤mid (lifted E a h) ∧ mid (lifted E a h)≤a+ell/2+eta := by
  obtain ⟨H1,H2⟩ := lifted_extrema h
  obtain ⟨hl1,hl2⟩ := abs_le.mp H1
  obtain ⟨hh1,hh2⟩ := abs_le.mp H2
  unfold mid
  constructor <;> linarith

theorem lifted_mid_range {E : NonemptyCompacts Circle} {a : ℝ} (h : Fit E a) :
    ell/2-eta≤mid (lifted E a h) ∧ mid (lifted E a h)≤1-ell/2+eta := by
  have H := lifted_mid_bounds h
  exact ⟨by linarith [h.1.1,H.1],by linarith [h.1.2,H.2]⟩

/-- Two short real lifts of the same angular support differ by one common
integer translation. No connectivity is assumed. -/
theorem same_lifts_shift {T U : NonemptyCompacts ℝ} (h : liftAngle T=liftAngle U)
    (hw : width T+width U<1) :
    ∃ k : ℤ, (∀ x∈T, ∃ y∈U, x=y+(k:ℝ)) ∧ (∀ y∈U, ∃ x∈T, x=y+(k:ℝ)) := by
  have matchT (x : ℝ) (hx : x∈T) : ∃ y∈U, ang x=ang y := by
    have H := (liftAngle_mem T _).mpr ⟨x,hx,rfl⟩
    rw [h] at H
    obtain ⟨y,hy,he⟩ := (liftAngle_mem U _).mp H
    exact ⟨y,hy,he.symm⟩
  have matchU (y : ℝ) (hy : y∈U) : ∃ x∈T, ang x=ang y := by
    have H := (liftAngle_mem U _).mpr ⟨y,hy,rfl⟩
    rw [←h] at H
    exact (liftAngle_mem T _).mp H
  obtain ⟨x0,hx0⟩ := T.nonempty
  obtain ⟨y0,hy0,h0⟩ := matchT x0 hx0
  obtain ⟨k,hk⟩ := ang_eq_shift h0
  have common (x : ℝ) (hx : x∈T) (y : ℝ) (hy : y∈U) (hxy : ang x=ang y) : x=y+(k:ℝ) := by
    obtain ⟨j,hj⟩ := ang_eq_shift hxy
    have Hx := abs_le.mp (width_bound hx hx0)
    have Hy := abs_le.mp (width_bound hy hy0)
    have he : j=k := by
      rcases lt_trichotomy j k with hl|he|hg
      · have H : (j:ℝ)+1≤k := by exact_mod_cast (show j+1≤k by omega)
        linarith [Hx.1,Hy.2]
      · exact he
      · have H : (k:ℝ)+1≤j := by exact_mod_cast (show k+1≤j by omega)
        linarith [Hx.2,Hy.1]
    simpa [he] using hj
  refine ⟨k,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,he⟩ := matchT x hx
    exact ⟨y,hy,common x hx y hy he⟩
  · intro y hy
    obtain ⟨x,hx,he⟩ := matchU y hy
    exact ⟨x,hx,common x hx y hy he⟩

theorem extrema_shift {T U : NonemptyCompacts ℝ} {k : ℤ}
    (H : ∀ x∈T, ∃ y∈U, x=y+(k:ℝ)) (H' : ∀ y∈U, ∃ x∈T, x=y+(k:ℝ)) :
    low T=low U+(k:ℝ) ∧ high T=high U+(k:ℝ) := by
  obtain ⟨y,hy,he⟩ := H (low T) (low_mem T)
  obtain ⟨x,hx,he'⟩ := H' (low U) (low_mem U)
  obtain ⟨y',hy',hf⟩ := H (high T) (high_mem T)
  obtain ⟨x',hx',hf'⟩ := H' (high U) (high_mem U)
  exact ⟨by linarith [low_le hy,low_le hx],by linarith [le_high hy',le_high hx']⟩

theorem lifted_same_mid {E : NonemptyCompacts Circle} {a b : ℝ} (ha : Fit E a) (hb : Fit E b) :
    mid (lifted E a ha)=mid (lifted E b hb) := by
  have he : liftAngle (lifted E a ha)=liftAngle (lifted E b hb) := by rw [lifted_angle,lifted_angle]
  have hw : width (lifted E a ha)+width (lifted E b hb)<1 := by
    have h1 := lifted_width ha; have h2 := lifted_width hb
    norm_num [ell,eta] at h1 h2
    linarith
  obtain ⟨k,H,H'⟩ := same_lifts_shift he hw
  have hExt := extrema_shift H H'
  have hmid : mid (lifted E a ha)=mid (lifted E b hb)+(k:ℝ) := by unfold mid; linarith [hExt.1,hExt.2]
  have hA := lifted_mid_range ha
  have hB := lifted_mid_range hb
  have hk : k=0 := by
    rcases lt_trichotomy k 0 with hl|he|hg
    · have hh : (k:ℝ)≤ -1 := by exact_mod_cast (show k≤-1 by omega)
      norm_num [ell,eta] at hA hB
      linarith [hA.1,hB.2]
    · exact he
    · have hh : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
      norm_num [ell,eta] at hA hB
      linarith [hA.2,hB.1]
  simpa [hk] using hmid

/-- The globally consistent real angular center, normalized in turns. -/
def center (E : AngularDomain) : ℝ :=
  mid (lifted E.val (Classical.choose E.property) (Classical.choose_spec E.property))

theorem center_eq_lift (E : AngularDomain) {a : ℝ} (h : Fit E.val a) :
    center E=mid (lifted E.val a h) :=
  lifted_same_mid (Classical.choose_spec E.property) h

theorem center_range (E : AngularDomain) :
    ell/2-eta≤center E ∧ center E≤1-ell/2+eta :=
  lifted_mid_range (Classical.choose_spec E.property)

/-- Lift Hausdorff distance does not increase for two supports in a common
short coordinate window. -/
theorem lifted_dist_le {E F : NonemptyCompacts Circle} {a : ℝ} (hE : Fit E a) (hF : Fit F a) :
    dist (lifted E a hE) (lifted F a hF)≤dist E F := by
  by_contra h
  let r := (dist (lifted E a hE) (lifted F a hF)+dist E F)/2
  have hr : 0≤r := by dsimp [r]; positivity
  have hrd : dist E F<r := by dsimp [r]; linarith [lt_of_not_ge h]
  have H : dist (lifted E a hE) (lifted F a hF)≤r := by
    apply nc_dist_le hr
    · intro x hx
      have hx' : ang x∈E := hx.2
      obtain ⟨z,hz,hd⟩ := nc_near hx' hrd
      obtain ⟨y,hy,he⟩ := lift_exists hF hz
      have b1 := lifted_bounds hE hx
      have b2 := lifted_bounds hF (show y∈lifted F a hF from hy)
      have hh : |x-y|≤1/2 := by
        apply abs_le.mpr
        norm_num [ell,eta] at b1 b2
        constructor <;> linarith [b1.1,b1.2,b2.1,b2.2]
      rw [←he,ang_dist_eq hh] at hd
      exact ⟨y,hy,by rw [Real.dist_eq]; exact hd.le⟩
    · intro y hy
      have hy' : ang y∈F := hy.2
      obtain ⟨z,hz,hd⟩ := nc_near hy' (by rwa [dist_comm])
      obtain ⟨x,hx,he⟩ := lift_exists hE hz
      have b1 := lifted_bounds hE (show x∈lifted E a hE from hx)
      have b2 := lifted_bounds hF hy
      have hh : |y-x|≤1/2 := by
        apply abs_le.mpr
        norm_num [ell,eta] at b1 b2
        constructor <;> linarith [b1.1,b1.2,b2.1,b2.2]
      rw [←he,ang_dist_eq hh] at hd
      exact ⟨x,hx,by rw [Real.dist_eq]; exact hd.le⟩
  dsimp [r] at H
  linarith [lt_of_not_ge h]

theorem mid_dist_le (T U : NonemptyCompacts ℝ) :
    dist (mid T) (mid U)≤dist T U := by
  rw [Real.dist_eq]
  apply abs_le.mpr
  unfold mid
  have h1 := low_diff_le T U
  have h2 := low_diff_le U T
  have h3 := high_diff_le T U
  have h4 := high_diff_le U T
  rw [dist_comm U T] at h2 h4
  constructor <;> linarith

theorem center_cont : Continuous center := by
  apply continuous_iff_continuousAt.mpr
  intro E
  apply (Metric.continuousAt_iff (α:=AngularDomain)).mpr
  intro ε hε
  let a := Classical.choose E.property
  have hE := Classical.choose_spec E.property
  let δ := min ε (eta-dist E.val (circularArc a))
  have hδ : 0<δ := lt_min hε (sub_pos.mpr hE.2)
  refine ⟨δ,hδ,?_⟩
  intro F hF
  change dist F.val E.val<δ at hF
  have hfitF : Fit F.val a := by
    refine ⟨hE.1,?_⟩
    have H := dist_triangle F.val E.val (circularArc a)
    have H' := hF.trans_le (min_le_right _ _)
    linarith
  rw [center_eq_lift F hfitF,center_eq_lift E hE]
  exact ((mid_dist_le _ _).trans (lifted_dist_le hfitF hE)).trans_lt (hF.trans_le (min_le_left _ _))

/-- Every angular point of a fit support is uniformly close to the real
midpoint representative; the estimate explicitly includes disconnected sets. -/
theorem center_point_bound {E : AngularDomain} {z : Circle} (hz : z∈E.val) :
    dist z (ang (center E))≤(ell+2*eta)/2 := by
  let a := Classical.choose E.property
  have h := Classical.choose_spec E.property
  obtain ⟨x,hx,rfl⟩ := lift_exists h hz
  rw [center_eq_lift E h]
  apply (ang_dist_le _ _).trans
  apply abs_le.mpr
  unfold mid
  have h1 := low_le (show x∈lifted E.val a h from hx)
  have h2 := le_high (show x∈lifted E.val a h from hx)
  have hw := lifted_width h
  unfold width at hw
  constructor <;> linarith

#print axioms center_cont
#print axioms center_point_bound
#print axioms same_lifts_shift
end
end Spiral
