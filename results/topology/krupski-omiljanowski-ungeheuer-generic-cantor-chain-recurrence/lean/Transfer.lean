import Extension
open scoped Topology
open Set Metric Filter Function Relation
namespace KOU
noncomputable section
universe u v
variable {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]

def SmallANR (T : Type u) [MetricSpace T] [CompactSpace T] : Prop :=
  ∀ δ>0, ∃ S : Set T, IsCompact S ∧ S.Nonempty ∧ PerfectSpace S ∧ ANR S ∧
    ∃ r : C(T,S), (∀ y : S, r y=y) ∧ ∀ x:T, dist (r x:T) x<δ

def good (ε : ℝ) : Set C(X,X) :=
  {h | ∀ x∈CR h, ∃ y∈CR h, y≠x ∧ dist y x<ε}

/-- Strict ambient pullback of a closed-ball trap, with explicit open interior. -/
theorem pullback_open {S : Set X} (r : C(X,S)) (z : S) (ρ : ℝ) :
    r ⁻¹' ball z ρ ⊆ interior (r ⁻¹' closedBall z ρ) :=
  interior_maximal (preimage_mono ball_subset_closedBall) (isOpen_ball.preimage r.continuous)

/-- Key novel transfer: an arbitrarily small retraction onto a perfect ANR
    gives an entire open ball of ambient maps with epsilon-non-isolated CR. -/
theorem interior_good_dense (hNE : NonemptyCRPrior.{u}) (hClosed : ClosedCRPrior.{u})
    (hUSC : USCPrior.{u}) (hRetr : RetractCRPrior.{u}) (hExt : ANRExtensionPrior.{u})
    (hSmall : SmallANR X) {ε : ℝ} (hε : 0<ε) :
    Dense (interior (good (X:=X) ε)) := by
  classical
  rw [Metric.dense_iff]
  intro f ω hω
  obtain ⟨d,hd,hud⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous f.continuous) (ω/4) (by linarith)
  let δ : ℝ := min (ω/8) (min (ε/12) (d/2))
  have hδ : 0<δ := by unfold δ; positivity
  have hδω : δ≤ω/8 := min_le_left _ _
  have hδε : δ≤ε/12 := (min_le_right _ _).trans (min_le_left _ _)
  have hδd : δ≤d/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨S,hS,hSn,hPerf,hANR,r,hFix,hSmallr⟩ := hSmall δ hδ
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  letI : Nonempty S := hSn.to_subtype
  letI : PerfectSpace S := hPerf
  let inc : C(S,X) := ⟨Subtype.val,continuous_subtype_val⟩
  let g : C(S,S) := r.comp (f.comp inc)
  let F : C(X,X) := inc.comp (g.comp r)
  have hF : dist F f<ω/2 := by
    apply ContinuousMap.dist_lt_of_nonempty
    intro x
    have h1 := hSmallr (f (r x:X))
    have h2 : dist (f (r x:X)) (f x)<ω/4 := hud (by linarith [hSmallr x])
    have h3 := dist_triangle (F x) (f (r x:X)) (f x)
    change dist (F x) (f (r x:X))<δ at h1
    linarith
  have hCRF : CR F = Subtype.val '' CR g := hRetr X S hS.isClosed r hFix g
  have hCg : IsCompact (CR g) := (hClosed S g).isCompact
  obtain ⟨P,hP,hPfin,hCover⟩ := hCg.finite_cover_balls (by linarith : 0<ε/4)
  letI : Finite P := hPfin.to_subtype
  let p : P→S := Subtype.val
  have hp (i : P) : p i∈CR g := hP i.property
  let O : Set X := ⋃ i : P, ball (p i:X) (ε/3)
  have hO : IsOpen O := isOpen_iUnion (fun _ => isOpen_ball)
  have hFO : CR F ⊆ O := by
    rw [hCRF]
    rintro x ⟨y,hy,rfl⟩
    obtain ⟨a,hay⟩ := mem_iUnion.mp (hCover hy)
    -- the double indexed union has membership in one P-ball
    obtain ⟨ha',hy'⟩ := mem_iUnion.mp hay
    exact mem_iUnion.mpr ⟨⟨a,ha'⟩,by
      change dist y a<ε/3
      linarith [show dist y a<ε/4 from hy']⟩
  obtain ⟨η,hη,hUS⟩ := hUSC X F O hO hFO
  let τ : ℝ := min (η/3) (ω/6)
  have hτ : 0<τ := by unfold τ; positivity
  have hτη : τ≤η/3 := min_le_left _ _
  have hτω : τ≤ω/6 := min_le_right _ _
  obtain ⟨D⟩ := generate_traps p g hp (hExt S hANR) hτ (by linarith : 0<ε/6)
  let G : C(X,X) := inc.comp (D.G.comp r)
  have hGF : dist G F<τ := by
    apply ContinuousMap.dist_lt_of_nonempty
    intro x
    exact (ContinuousMap.dist_apply_le_dist (f:=D.G) (g:=g) (r x)).trans_lt D.close
  have hGf : dist G f<ω := by linarith [dist_triangle G F f]
  let L (a : Index D.n) : Set X := r ⁻¹' closedBall (D.z a) D.ρ
  have hLC (a : Index D.n) : IsCompact (L a) := (isClosed_closedBall.preimage r.continuous).isCompact
  have hLN (a : Index D.n) : (L a).Nonempty := by
    refine ⟨(D.z a:X),?_⟩
    change r (D.z a:X)∈closedBall (D.z a) D.ρ
    rw [hFix]
    exact mem_closedBall_self D.ρpos.le
  have hLD : Pairwise (fun a b : Index D.n => Disjoint (L a) (L b)) := fun a b hab =>
    (D.disjoint hab).preimage r
  obtain ⟨ν,hν,hUr⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous r.continuous) D.ρ D.ρpos
  let ζ := min ν τ
  have hζ : 0<ζ := lt_min hν hτ
  have hζν : ζ≤ν := min_le_left _ _
  have hζτ : ζ≤τ := min_le_right _ _
  have hgood : ball G ζ ⊆ good (X:=X) ε := by
    intro H hHG x hx
    have hHG' : dist H G<ζ := hHG
    have hHF : dist H F<η := by linarith [dist_triangle H G F]
    have hstep_strict (a : Index D.n) : MapsTo H (L a) (interior (L (indexNext D.hn a))) := by
      intro y hy
      apply pullback_open r _ _
      have hGy : G y = (D.z (indexNext D.hn a):X) := by
        change (D.G (r y):X)=(D.z (indexNext D.hn a):X)
        rw [D.constant a (r y) hy]
      have hHy : dist (H y) (G y)<ν :=
        (ContinuousMap.dist_apply_le_dist (f:=H) (g:=G) y).trans_lt (hHG'.trans_le hζν)
      have hrHy := hUr hHy
      rw [hGy,hFix] at hrHy
      exact hrHy
    have hstep (a : Index D.n) : MapsTo H (L a) (L (indexNext D.hn a)) :=
      fun y hy => interior_subset (hstep_strict a hy)
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hUS H hHF hx)
    have hq (s : Bool) : ∃ q∈L (firstIndex D.hn i s), q∈CR H :=
      CR_in_cycle hNE (D.hn i) (fun j => L ⟨i,s,j⟩)
        (hLC _) (hLN _) (fun j => hstep ⟨i,s,j⟩)
    obtain ⟨q0,hq0,hq0R⟩ := hq false
    obtain ⟨q1,hq1,hq1R⟩ := hq true
    have hneq : q0≠q1 := by
      intro h
      exact Set.disjoint_left.mp (hLD (first_ne D.hn i)) hq0 (h ▸ hq1)
    have hnear (s : Bool) (q : X) (hq : q∈L (firstIndex D.hn i s)) :
        dist q x<ε := by
      have H1 := hSmallr q
      have H2 : dist (r q) (D.z (firstIndex D.hn i s))≤D.ρ := hq
      have H3 := D.near i s
      have H4 : dist x (p i:X)<ε/3 := hi
      have H5 := dist_triangle q (r q:X) x
      have H6 := dist_triangle (r q:X) (D.z (firstIndex D.hn i s):X) x
      have H7 := dist_triangle (D.z (firstIndex D.hn i s):X) (p i:X) x
      rw [dist_comm q (r q:X)] at H5
      rw [dist_comm (p i:X) x] at H7
      change dist (r q) (D.z (firstIndex D.hn i s))≤D.ρ at H2
      -- subtype distances are definitionally ambient distances
      change dist (r q:X) (D.z (firstIndex D.hn i s):X)≤D.ρ at H2
      change dist (D.z (firstIndex D.hn i s):X) (p i:X)+D.ρ<ε/6 at H3
      linarith
    by_cases hqx : q0=x
    · exact ⟨q1,hq1R,(fun e => hneq (hqx.trans e.symm)),hnear true q1 hq1⟩
    · exact ⟨q0,hq0R,hqx,hnear false q0 hq0⟩
  refine ⟨G,hGf,?_⟩
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ball_mem_nhds G hζ) hgood)

/-- Generic perfectness for arbitrarily small perfect ANR retracts. -/
theorem generic_perfect (hNE : NonemptyCRPrior.{u}) (hClosed : ClosedCRPrior.{u})
    (hUSC : USCPrior.{u}) (hRetr : RetractCRPrior.{u}) (hExt : ANRExtensionPrior.{u})
    (hSmall : SmallANR X) :
    ∀ᶠ f : C(X,X) in residual C(X,X), Perfect (CR f) := by
  have hd (n : ℕ) : ∀ᶠ f : C(X,X) in residual C(X,X), f∈good (X:=X) ((1/2:ℝ)^n) := by
    apply Filter.mem_of_superset (residual_of_dense_open isOpen_interior
      (interior_good_dense hNE hClosed hUSC hRetr hExt hSmall (by positivity))) interior_subset
  filter_upwards [eventually_countable_forall.mpr hd] with f hf
  refine ⟨hClosed X f, preperfect_of_dist ?_⟩
  intro x hx ε hε
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
  obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  obtain ⟨y,hy,hneq,hd'⟩ := hf n x hx
  exact ⟨y,hy,hneq,hd'.trans hn⟩
end
end KOU
