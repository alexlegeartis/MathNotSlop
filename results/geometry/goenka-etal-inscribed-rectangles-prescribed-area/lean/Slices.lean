import Geometry
open Set Function MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology Pointwise BigOperators
namespace PrescribedRectangle
noncomputable section

def projection (K : Set Plane) : Set ℝ := Prod.snd '' K
def ylo (K : Set Plane) : ℝ := sInf (projection K)
def yhi (K : Set Plane) : ℝ := sSup (projection K)
def slice (K : Set Plane) (y : ℝ) : Set ℝ := {x | (x,y)∈K}
def left (K : Set Plane) (y : ℝ) : ℝ := sInf (slice K y)
def right (K : Set Plane) (y : ℝ) : ℝ := sSup (slice K y)
def width (K : Set Plane) (y : ℝ) : ℝ := right K y-left K y

theorem projection_compact {K : Set Plane} (hc : IsCompact K) : IsCompact (projection K) :=
  hc.image continuous_snd
theorem projection_convex {K : Set Plane} (hc : Convex ℝ K) : Convex ℝ (projection K) :=
  hc.linear_image (LinearMap.snd ℝ ℝ ℝ)

theorem slice_compact {K : Set Plane} (hc : IsCompact K) (y : ℝ) : IsCompact (slice K y) := by
  have he : slice K y=Prod.fst '' (K∩{p | p.2=y}) := by
    ext x
    constructor
    · intro hx; exact ⟨(x,y),⟨hx,rfl⟩,rfl⟩
    · rintro ⟨p,⟨hp,he⟩,rfl⟩
      change (p.1,y)∈K
      have he' : p.2=y := he
      rw [←he']
      exact hp
  rw [he]
  exact (hc.inter_right (isClosed_eq continuous_snd continuous_const)).image continuous_fst

theorem slice_convex {K : Set Plane} (hc : Convex ℝ K) (y : ℝ) : Convex ℝ (slice K y) := by
  intro x hx z hz a b ha hb hab
  have hh := hc hx hz ha hb hab
  change (a*x+b*z,a*y+b*y)∈K at hh
  have he : a*y+b*y=y := by nlinarith [congrArg (·*y) hab]
  rw [he] at hh
  exact hh

theorem projection_nonempty {K : Set Plane} (hK : ConvexBody K) : (projection K).Nonempty :=
  (hK.2.2.mono interior_subset).image Prod.snd
theorem projection_ylo_mem {K : Set Plane} (hK : ConvexBody K) : ylo K∈projection K :=
  (projection_compact hK.1).sInf_mem (projection_nonempty hK)
theorem projection_yhi_mem {K : Set Plane} (hK : ConvexBody K) : yhi K∈projection K :=
  (projection_compact hK.1).sSup_mem (projection_nonempty hK)

theorem projection_eq {K : Set Plane} (hK : ConvexBody K) : projection K=Icc (ylo K) (yhi K) := by
  ext y
  constructor
  · intro hy
    exact ⟨csInf_le (projection_compact hK.1).bddBelow hy,le_csSup (projection_compact hK.1).bddAbove hy⟩
  · intro hy
    exact (projection_convex hK.2.1).ordConnected.out (projection_ylo_mem hK) (projection_yhi_mem hK) hy

theorem slice_nonempty_iff {K : Set Plane} {y : ℝ} : (slice K y).Nonempty↔y∈projection K := by
  constructor
  · rintro ⟨x,hx⟩; exact ⟨(x,y),hx,rfl⟩
  · rintro ⟨p,hp,rfl⟩; exact ⟨p.1,hp⟩

theorem left_mem {K : Set Plane} (hK : ConvexBody K) {y : ℝ} (hy : y∈projection K) :
    (left K y,y)∈K :=
  (slice_compact hK.1 y).sInf_mem (slice_nonempty_iff.mpr hy)
theorem right_mem {K : Set Plane} (hK : ConvexBody K) {y : ℝ} (hy : y∈projection K) :
    (right K y,y)∈K :=
  (slice_compact hK.1 y).sSup_mem (slice_nonempty_iff.mpr hy)

theorem slice_eq {K : Set Plane} (hK : ConvexBody K) {y : ℝ} (hy : y∈projection K) :
    slice K y=Icc (left K y) (right K y) := by
  ext x
  constructor
  · intro hx
    exact ⟨csInf_le (slice_compact hK.1 y).bddBelow hx,le_csSup (slice_compact hK.1 y).bddAbove hx⟩
  · intro hx
    exact (slice_convex hK.2.1 y).ordConnected.out (left_mem hK hy) (right_mem hK hy) hx

theorem width_nonneg {K : Set Plane} (hK : ConvexBody K) {y : ℝ} (hy : y∈projection K) :
    0≤width K y := by
  have h := le_csSup (slice_compact hK.1 y).bddAbove (show left K y∈slice K y from left_mem hK hy)
  exact sub_nonneg.mpr h

theorem interior_projection {K : Set Plane} (hK : ConvexBody K) {p : Plane} (hp : p∈interior K) :
    ylo K<p.2 ∧ p.2<yhi K := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have hlo : (p.1,p.2-ε/2)∈Metric.ball p ε := by
    rw [Metric.mem_ball,Prod.dist_eq]
    simp [abs_of_pos hε,hε,show ε/2<ε by linarith]
  have hhi : (p.1,p.2+ε/2)∈Metric.ball p ε := by
    rw [Metric.mem_ball,Prod.dist_eq]
    simp [abs_of_pos hε,hε,show ε/2<ε by linarith]
  have hlo' := csInf_le (projection_compact hK.1).bddBelow (show p.2-ε/2∈projection K from ⟨_,hball hlo,rfl⟩)
  have hhi' := le_csSup (projection_compact hK.1).bddAbove (show p.2+ε/2∈projection K from ⟨_,hball hhi,rfl⟩)
  change ylo K≤p.2-ε/2 at hlo'
  change p.2+ε/2≤yhi K at hhi'
  exact ⟨by linarith,by linarith⟩

theorem projection_lt {K : Set Plane} (hK : ConvexBody K) : ylo K<yhi K := by
  obtain ⟨p,hp⟩ := hK.2.2
  exact (interior_projection hK hp).1.trans (interior_projection hK hp).2

theorem left_frontier {K : Set Plane} (hK : ConvexBody K) {y : ℝ} (hy : y∈projection K) :
    (left K y,y)∈frontier K := by
  rw [frontier,hK.1.isClosed.closure_eq]
  refine ⟨left_mem hK hy,fun hint=>?_⟩
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  have hmem : (left K y-ε/2,y)∈Metric.ball (left K y,y) ε := by
    rw [Metric.mem_ball,Prod.dist_eq]
    simp [abs_of_pos hε,hε,show ε/2<ε by linarith]
  have hh := csInf_le (slice_compact hK.1 y).bddBelow (show left K y-ε/2∈slice K y from hball hmem)
  change left K y≤left K y-ε/2 at hh
  linarith

theorem right_frontier {K : Set Plane} (hK : ConvexBody K) {y : ℝ} (hy : y∈projection K) :
    (right K y,y)∈frontier K := by
  rw [frontier,hK.1.isClosed.closure_eq]
  refine ⟨right_mem hK hy,fun hint=>?_⟩
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  have hmem : (right K y+ε/2,y)∈Metric.ball (right K y,y) ε := by
    rw [Metric.mem_ball,Prod.dist_eq]
    simp [abs_of_pos hε,hε,show ε/2<ε by linarith]
  have hh := le_csSup (slice_compact hK.1 y).bddAbove (show right K y+ε/2∈slice K y from hball hmem)
  change right K y+ε/2≤right K y at hh
  linarith

theorem width_pos_of_interior {K : Set Plane} (hK : ConvexBody K) {p : Plane} (hp : p∈interior K) :
    0<width K p.2 := by
  have hy : p.2∈projection K := ⟨p,interior_subset hp,rfl⟩
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have hmem : (p.1+ε/2,p.2)∈Metric.ball p ε := by
    rw [Metric.mem_ball,Prod.dist_eq]
    simp [abs_of_pos hε,hε,show ε/2<ε by linarith]
  have h1 := csInf_le (slice_compact hK.1 p.2).bddBelow (show p.1∈slice K p.2 from (show p∈K from interior_subset hp))
  have h2 := le_csSup (slice_compact hK.1 p.2).bddAbove (show p.1+ε/2∈slice K p.2 from hball hmem)
  change left K p.2≤p.1 at h1
  change p.1+ε/2≤right K p.2 at h2
  unfold width
  linarith

theorem strict_width_zero_extreme {K : Set Plane} (hK : ConvexBody K) (hs : StrictConvex ℝ K)
    {y : ℝ} (hy : y=ylo K ∨ y=yhi K) : width K y=0 := by
  have hy' : y∈projection K := hy.elim (fun h=>h.symm ▸ projection_ylo_mem hK) (fun h=>h.symm ▸ projection_yhi_mem hK)
  by_contra hn
  have hneq : (left K y,y)≠(right K y,y) := fun he=>hn (by
    have hh : left K y=right K y := congrArg Prod.fst he
    unfold width
    rw [hh,sub_self])
  have hi := hs (left_mem hK hy') (right_mem hK hy') hneq (by norm_num : 0<(1/2:ℝ))
    (by norm_num : 0<(1/2:ℝ)) (by norm_num : (1/2:ℝ)+1/2=1)
  have hp := interior_projection hK hi
  change ylo K < (1/2:ℝ)*y+(1/2:ℝ)*y ∧ (1/2:ℝ)*y+(1/2:ℝ)*y<yhi K at hp
  rcases hy with he|he <;> linarith

theorem strict_interior_projection_fiber {K : Set Plane} (hK : ConvexBody K) (hs : StrictConvex ℝ K)
    {y : ℝ} (hy : y∈Ioo (ylo K) (yhi K)) : ∃ x : ℝ,(x,y)∈interior K := by
  obtain ⟨p,hp,hplo⟩ := projection_ylo_mem hK
  obtain ⟨q,hq,hqhi⟩ := projection_yhi_mem hK
  have hlt : p.2<q.2 := by rw [hplo,hqhi]; exact projection_lt hK
  let t : ℝ := (y-p.2)/(q.2-p.2)
  have ht : 0<t := div_pos (by linarith [hy.1]) (by linarith)
  have ht1 : t<1 := (div_lt_one (by linarith)).mpr (by linarith [hy.2])
  have hne : p≠q := fun he=> (ne_of_lt hlt) (congrArg Prod.snd he)
  have hi := hs hp hq hne (sub_pos.mpr ht1) ht (by ring)
  have he : (1-t)*p.2+t*q.2=y := by
    dsimp [t]
    field_simp [ne_of_gt (sub_pos.mpr hlt)]
    ring
  change ((1-t)*p.1+t*q.1,(1-t)*p.2+t*q.2)∈interior K at hi
  rw [he] at hi
  exact ⟨_,hi⟩

theorem left_convex {K : Set Plane} (hK : ConvexBody K) :
    ConvexOn ℝ (projection K) (left K) := by
  refine ⟨projection_convex hK.2.1,?_⟩
  intro y hy z hz a b ha hb hab
  have hh := hK.2.1 (left_mem hK hy) (left_mem hK hz) ha hb hab
  change (a*left K y+b*left K z,a*y+b*z)∈K at hh
  exact csInf_le (slice_compact hK.1 (a*y+b*z)).bddBelow hh

theorem right_concave {K : Set Plane} (hK : ConvexBody K) :
    ConcaveOn ℝ (projection K) (right K) := by
  refine ⟨projection_convex hK.2.1,?_⟩
  intro y hy z hz a b ha hb hab
  have hh := hK.2.1 (right_mem hK hy) (right_mem hK hz) ha hb hab
  change (a*right K y+b*right K z,a*y+b*z)∈K at hh
  exact le_csSup (slice_compact hK.1 (a*y+b*z)).bddAbove hh

theorem endpoints_bound {K : Set Plane} (hK : ConvexBody K) :
    ∃ M : ℝ,0≤M ∧ ∀ y∈projection K, |left K y|≤M ∧ |right K y|≤M := by
  have hn := hK.2.2.mono interior_subset
  obtain ⟨p,hp,hm⟩ := hK.1.exists_isMaxOn hn (continuous_abs.comp continuous_fst).continuousOn
  exact ⟨|p.1|,abs_nonneg _,fun y hy=>⟨hm (left_mem hK hy),hm (right_mem hK hy)⟩⟩

-- Bounds on secant slopes give a uniform Lipschitz estimate on every interior closed interval.
theorem convex_inner_lipschitz {f : ℝ→ℝ} {a b d M : ℝ}
    (hf : ConvexOn ℝ (Icc a b) f) (hd : 0<d) (hM : 0≤M)
    (hbound : ∀ x∈Icc a b, |f x|≤M) :
    ∀ x∈Icc (a+d) (b-d),∀ y∈Icc (a+d) (b-d),
      |f y-f x|≤(2*M/d)*|y-x| := by
  have forward (x y : ℝ) (hx : x∈Icc (a+d) (b-d)) (hy : y∈Icc (a+d) (b-d)) (hxy : x<y) :
      |f y-f x|≤(2*M/d)*|y-x| := by
    have hax : a<x := by linarith [hx.1]
    have hyb : y<b := by linarith [hy.2]
    have hab : a≤b := by linarith
    have hax' : x∈Icc a b := ⟨hax.le,by linarith⟩
    have hyb' : y∈Icc a b := ⟨by linarith,hyb.le⟩
    have h1 := hf.slope_mono_adjacent (show a∈Icc a b from ⟨le_rfl,hab⟩) hyb' hax hxy
    have h2 := hf.slope_mono_adjacent hax' (show b∈Icc a b from ⟨hab,le_rfl⟩) hxy hyb
    have haB := abs_le.mp (hbound a ⟨le_rfl,hab⟩)
    have hbB := abs_le.mp (hbound b ⟨hab,le_rfl⟩)
    have hxB := abs_le.mp (hbound x hax')
    have hyB := abs_le.mp (hbound y hyb')
    have hc : 0≤2*M/d := by positivity
    have hlow : -(2*M/d)≤(f x-f a)/(x-a) := by
      apply (le_div_iff₀ (sub_pos.mpr hax)).mpr
      have htemp : (2*M/d)*d=2*M := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left (show d≤x-a by linarith [hx.1]) hc]
    have hhigh : (f b-f y)/(b-y)≤2*M/d := by
      apply (div_le_iff₀ (sub_pos.mpr hyb)).mpr
      have htemp : (2*M/d)*d=2*M := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left (show d≤b-y by linarith [hy.2]) hc]
    rw [abs_of_pos (sub_pos.mpr hxy),abs_le]
    constructor
    · have hhh := (le_div_iff₀ (sub_pos.mpr hxy)).mp (hlow.trans h1)
      simpa only [neg_mul] using hhh
    · exact (div_le_iff₀ (sub_pos.mpr hxy)).mp (h2.trans hhigh)
  intro x hx y hy
  rcases lt_trichotomy x y with h|rfl|h
  · exact forward x y hx hy h
  · simp
  · simpa only [abs_sub_comm] using forward y x hy hx h

theorem chord_lipschitz {K : Set Plane} (hK : ConvexBody K) {d : ℝ} (hd : 0<d) :
    ∃ C : ℝ,0≤C ∧ ∀ x∈Icc (ylo K+d) (yhi K-d),∀ y∈Icc (ylo K+d) (yhi K-d),
      |left K y-left K x|≤C*|y-x| ∧ |right K y-right K x|≤C*|y-x| := by
  obtain ⟨M,hM,hbound⟩ := endpoints_bound hK
  rw [projection_eq hK] at hbound
  have hl := left_convex hK
  have hr := right_concave hK
  rw [projection_eq hK] at hl hr
  refine ⟨2*M/d,by positivity,?_⟩
  intro x hx y hy
  refine ⟨convex_inner_lipschitz hl hd hM (fun x hx=>(hbound x hx).1) x hx y hy,?_⟩
  have hh := convex_inner_lipschitz hr.neg hd hM (fun x hx=>by simpa using (hbound x hx).2) x hx y hy
  simpa only [Pi.neg_apply,neg_sub_neg,abs_sub_comm] using hh

-- At a positive-area horizontal overlap the extreme heights correspond to length exactly r.
theorem overlap_slice {K : Set Plane} (hK : ConvexBody K) {r y : ℝ} (hr : 0≤r) (hy : y∈projection K) :
    slice (overlap K (r,0)) y=Icc (left K y) (right K y-r) := by
  ext x
  change ((x,y)∈K ∧ (x,y)+(r,0)∈K) ↔ _
  simp only [Prod.mk_add_mk,add_zero]
  have hx : (x,y)∈K ↔ x∈Icc (left K y) (right K y) :=
    show x∈slice K y ↔ _ by rw [slice_eq hK hy]
  have hx' : (x+r,y)∈K ↔ x+r∈Icc (left K y) (right K y) :=
    show x+r∈slice K y ↔ _ by rw [slice_eq hK hy]
  rw [hx,hx']
  simp only [mem_Icc]
  constructor
  · rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩; exact ⟨h1,by linarith⟩
  · rintro ⟨h1,h2⟩; exact ⟨⟨h1,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem overlap_proj_subset {K : Set Plane} (v : Plane) :
    projection (overlap K v)⊆projection K := by
  rintro y ⟨p,hp,rfl⟩
  exact ⟨p,hp.1,rfl⟩

theorem overlap_level {K : Set Plane} (hK : ConvexBody K) {r : ℝ} (hr : 0<r) {y : ℝ} (hy : y∈projection K) :
    y∈projection (overlap K (r,0)) ↔ r≤width K y := by
  rw [←slice_nonempty_iff,overlap_slice hK hr.le hy]
  rw [nonempty_Icc]
  unfold width
  constructor <;> intro h <;> linarith

theorem overlap_projection_inside {K : Set Plane} (hK : ConvexBody K) (hs : StrictConvex ℝ K)
    {r : ℝ} (hr : 0<r) :
    projection (overlap K (r,0))⊆Ioo (ylo K) (yhi K) := by
  rintro y ⟨p,hp,rfl⟩
  have hne : p≠p+(r,0) := fun he=>by
    have hh := congrArg Prod.fst he
    change p.1=p.1+r at hh
    linarith
  have hi := hs hp.1 hp.2 hne (by norm_num : 0<(1/2:ℝ)) (by norm_num : 0<(1/2:ℝ)) (by norm_num : (1/2:ℝ)+1/2=1)
  have hh := interior_projection hK hi
  change ylo K < (1/2:ℝ)*p.2+(1/2:ℝ)*(p.2+0) ∧ (1/2:ℝ)*p.2+(1/2:ℝ)*(p.2+0)<yhi K at hh
  exact ⟨by linarith,by linarith⟩

theorem overlap_width_exact {K : Set Plane} (hK : ConvexBody K) (hs : StrictConvex ℝ K)
    {r : ℝ} (hr : 0<r) (hc : ConvexBody (overlap K (r,0)))
    {y : ℝ} (hy : y=ylo (overlap K (r,0)) ∨ y=yhi (overlap K (r,0))) :
    width K y=r := by
  let C := overlap K (r,0)
  have hyc : y∈projection C := hy.elim (fun h=>h.symm ▸ projection_ylo_mem hc) (fun h=>h.symm ▸ projection_yhi_mem hc)
  have hyk := overlap_proj_subset (r,0) hyc
  have h0 := strict_width_zero_extreme hc (overlap_strict hs _) hy
  have he : slice C y=Icc (left K y) (right K y-r) := overlap_slice hK hr.le hyk
  have hle := (overlap_level hK hr hyk).mp hyc
  have hneq : left K y≤right K y-r := by unfold width at hle; linarith
  have hl : left C y=left K y := by change sInf (slice C y)=left K y; rw [he,csInf_Icc hneq]
  have hu : right C y=right K y-r := by change sSup (slice C y)=right K y-r; rw [he,csSup_Icc hneq]
  change right C y-left C y=0 at h0
  rw [hl,hu] at h0
  unfold width
  linarith

theorem overlap_width_gt {K : Set Plane} (hK : ConvexBody K) (hs : StrictConvex ℝ K)
    {r : ℝ} (hr : 0<r) (hc : ConvexBody (overlap K (r,0)))
    {y : ℝ} (hy : y∈Ioo (ylo (overlap K (r,0))) (yhi (overlap K (r,0)))) :
    r<width K y := by
  let C := overlap K (r,0)
  obtain ⟨x,hx⟩ := strict_interior_projection_fiber hc (overlap_strict hs _) hy
  have hyc : y∈projection C := ⟨(x,y),interior_subset hx,rfl⟩
  have hyk := overlap_proj_subset (r,0) hyc
  have he : slice C y=Icc (left K y) (right K y-r) := overlap_slice hK hr.le hyk
  have hle := (overlap_level hK hr hyk).mp hyc
  have hneq : left K y≤right K y-r := by unfold width at hle; linarith
  have hl : left C y=left K y := by change sInf (slice C y)=left K y; rw [he,csInf_Icc hneq]
  have hu : right C y=right K y-r := by change sSup (slice C y)=right K y-r; rw [he,csSup_Icc hneq]
  have hpos := width_pos_of_interior hc hx
  change 0<right C y-left C y at hpos
  rw [hl,hu] at hpos
  unfold width
  linarith

#print axioms chord_lipschitz
#print axioms overlap_width_exact
end
end PrescribedRectangle
