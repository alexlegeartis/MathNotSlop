import Polar
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Combination

open Set Metric
open scoped RealInnerProductSpace
namespace SOJ
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every linear functional attains its maximum on a compact nonempty set
at an extreme point. Maximize squared norm on its maximum face. -/
theorem exists_extreme_max {K : Set E} (hK : IsCompact K) (hn : K.Nonempty)
    (f : E →L[ℝ] ℝ) : ∃ v ∈ K.extremePoints ℝ, ∀ x ∈ K, f x ≤ f v := by
  obtain ⟨a,ha,hamax⟩ := hK.exists_isMaxOn hn f.continuous.continuousOn
  let F : Set E := K ∩ {y | f y = f a}
  have hF : IsCompact F := hK.inter_right (isClosed_eq f.continuous continuous_const)
  have hFn : F.Nonempty := ⟨a,ha,rfl⟩
  obtain ⟨v,hv,hvmax⟩ := hF.exists_isMaxOn hFn (continuous_norm.continuousOn : ContinuousOn (fun x:E=>‖x‖) F)
  have hvK : v ∈ K := hv.1
  have hva : f v = f a := hv.2
  refine ⟨v,mem_extremePoints_iff_left.mpr ⟨hvK,?_⟩,?_⟩
  · intro x hx y hy hseg
    obtain ⟨r,s,hr,hs,hrs,hxy⟩ := hseg
    have hfx : f x ≤ f a := hamax hx
    have hfy : f y ≤ f a := hamax hy
    have heq : r*f x+s*f y = f a := by
      have hh := congrArg f hxy
      simpa only [map_add,map_smul,smul_eq_mul,hva] using hh
    have hxeq : f x = f a := by
      by_contra hn
      have hh : f x < f a := lt_of_le_of_ne hfx hn
      nlinarith [mul_pos hr (sub_pos.mpr hh), mul_nonneg hs.le (sub_nonneg.mpr hfy), congrArg (fun t => t*f a) hrs]
    have hyeq : f y = f a := by
      by_contra hn
      have hh : f y < f a := lt_of_le_of_ne hfy hn
      nlinarith [mul_pos hs (sub_pos.mpr hh),mul_nonneg hr.le (sub_nonneg.mpr hfx),congrArg (fun t=> t*f a) hrs]
    have hxnorm : ‖x‖ ≤ ‖v‖ := hvmax (show x ∈ F from ⟨hx,hxeq⟩)
    have hynorm : ‖y‖ ≤ ‖v‖ := hvmax (show y ∈ F from ⟨hy,hyeq⟩)
    have hx2 : ‖x‖^2 ≤ ‖v‖^2 := by nlinarith [norm_nonneg x,norm_nonneg v]
    have hy2 : ‖y‖^2 ≤ ‖v‖^2 := by nlinarith [norm_nonneg y,norm_nonneg v]
    have hv2 : ‖v‖^2 = r*‖x‖^2+s*‖y‖^2-r*s*‖x-y‖^2 := by
      rw [← hxy,norm_add_sq_real, norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_pos hr,abs_of_pos hs,real_inner_smul_left,real_inner_smul_right,norm_sub_sq_real]
      have hrr : r*r+r*s = r := by nlinarith [congrArg (fun z=>r*z) hrs]
      have hss : s*s+r*s = s := by nlinarith [congrArg (fun z=>s*z) hrs]
      linear_combination (norm := ring) ‖x‖^2*hrr + ‖y‖^2*hss
    have hzero : x = y := by
      by_contra hn
      have hpos : 0 < r*s*‖x-y‖^2 := mul_pos (mul_pos hr hs) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) 2)
      have hh := add_le_add (mul_le_mul_of_nonneg_left hx2 hr.le) (mul_le_mul_of_nonneg_left hy2 hs.le)
      nlinarith [congrArg (fun t=>t*‖v‖^2) hrs]
    subst y
    simpa [← add_smul,hrs] using hxy
  · intro x hx
    rw [hva]
    exact hamax hx

/-- Finite-dimensional Minkowski/Krein–Milman, proved here by separation and
the extreme maximization lemma, with no external premise. -/
theorem closed_hull_extreme {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K) (hn : K.Nonempty) :
    closure (convexHull ℝ (K.extremePoints ℝ)) = K := by
  apply Subset.antisymm (closure_minimal (convexHull_min extremePoints_subset hc) hK.isClosed)
  intro x hx
  by_contra hbad
  obtain ⟨f,c,hf,hx'⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _).closure isClosed_closure hbad
  obtain ⟨v,hv,hmax⟩ := exists_extreme_max hK hn f
  have hvh := hf v (subset_closure (subset_convexHull ℝ _ hv))
  linarith [hmax x hx]

/-- Hull of two nonempty compact convex sets is compact: the segment join
is the continuous image of the product with the compact unit interval. -/
theorem compact_two_hull {A B : Set E} (hA : IsCompact A) (hB : IsCompact B)
    (ha : Convex ℝ A) (hb : Convex ℝ B) (hna : A.Nonempty) (hnb : B.Nonempty) :
    IsCompact (convexHull ℝ (A ∪ B)) := by
  let J : Set E := {z | ∃ x ∈ A, ∃ y ∈ B, z ∈ segment ℝ x y}
  have hJconv : Convex ℝ J := by
    rintro z₁ ⟨x₁,hx₁,y₁,hy₁,a₁,b₁,ha₁,hb₁,hab₁,rfl⟩
      z₂ ⟨x₂,hx₂,y₂,hy₂,a₂,b₂,ha₂,hb₂,hab₂,rfl⟩ p q hp hq hpq
    obtain ⟨x,hx,hxe⟩ := ha.exists_mem_add_smul_eq hx₁ hx₂ (mul_nonneg hp ha₁) (mul_nonneg hq ha₂)
    obtain ⟨y,hy,hye⟩ := hb.exists_mem_add_smul_eq hy₁ hy₂ (mul_nonneg hp hb₁) (mul_nonneg hq hb₂)
    refine ⟨x,hx,y,hy,p*a₁+q*a₂,p*b₁+q*b₂,by positivity,by positivity,?_,?_⟩
    · linear_combination p * hab₁ + q * hab₂ + hpq
    · rw [hxe,hye]; module
  have hAB : A ∪ B ⊆ J := by
    intro z hz
    rcases hz with hz|hz
    · obtain ⟨y,hy⟩ := hnb
      exact ⟨z,hz,y,hy,left_mem_segment ℝ z y⟩
    · obtain ⟨x,hx⟩ := hna
      exact ⟨x,hx,z,hz,right_mem_segment ℝ x z⟩
  have he : convexHull ℝ (A ∪ B) = J := by
    apply Subset.antisymm (convexHull_min hAB hJconv)
    rintro z ⟨x,hx,y,hy,hz⟩
    exact (convex_convexHull ℝ (A∪B)).segment_subset
      (subset_convexHull ℝ _ (Or.inl hx)) (subset_convexHull ℝ _ (Or.inr hy)) hz
  let dom : Set ((E×E)×ℝ) := (A ×ˢ B) ×ˢ Icc 0 1
  let F : (E×E)×ℝ → E := fun v=>v.2 • v.1.1 + (1-v.2) • v.1.2
  have hdom : IsCompact dom := (hA.prod hB).prod isCompact_Icc
  have hF : Continuous F := by fun_prop
  have hJ : J = F '' dom := by
    ext z
    constructor
    · rintro ⟨x,hx,y,hy,a,b,ha,hb,hab,heq⟩
      refine ⟨((x,y),a),⟨⟨hx,hy⟩,⟨ha,by linarith⟩⟩,?_⟩
      dsimp [F]
      rw [show 1-a = b by linarith,heq]
    · rintro ⟨⟨⟨x,y⟩,a⟩,⟨⟨hx,hy⟩,ha⟩,rfl⟩
      exact ⟨x,hx,y,hy,a,1-a,ha.1,sub_nonneg.mpr ha.2,by ring,rfl⟩
  rw [he,hJ]
  exact hdom.image hF

theorem reflect_neg_compact {K : Set E} (hc : IsCompact K) : IsCompact (reflect 0 K) := by
  have he : reflect (0:E) K = (fun x:E=> -x) '' K := by
    ext x; constructor
    · intro hx
      exact ⟨-x,by simpa [reflect] using hx,neg_neg _⟩
    · rintro ⟨y,hy,rfl⟩
      simpa [reflect] using hy
  rw [he]
  exact hc.image continuous_neg

/-- A minus observation's extreme polar points must choose one sign. -/
theorem extreme_sign {M : Set E} (hc : Convex ℝ M) (hcl : IsClosed M)
    (h0 : (0:E) ∈ interior M) :
    (polar (M ∩ reflect 0 M)).extremePoints ℝ ⊆ polar M ∪ reflect 0 (polar M) := by
  have hP := polar_compact_of_interior h0
  have hQ := reflect_neg_compact hP
  have hn : (polar M).Nonempty := ⟨0,polar_zero M⟩
  have hn' : (reflect 0 (polar M)).Nonempty := ⟨0,by simpa [reflect] using polar_zero M⟩
  have hh := compact_two_hull hP hQ (polar_convex M) (reflect_convex 0 (polar_convex M)) hn hn'
  rw [polar_inter_reflect hc hcl (interior_subset h0),hh.isClosed.closure_eq]
  exact extremePoints_convexHull_subset

end SOJ
