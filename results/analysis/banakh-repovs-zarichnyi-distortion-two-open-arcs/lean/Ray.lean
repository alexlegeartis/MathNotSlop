import Core
open Set Metric Filter Topology
namespace BRZ
noncomputable section

/-- Nagata's stronger four-point property, with the pair's own center
distances in each alternative. -/
def NP1 (X:Type*) [MetricSpace X] : Prop :=
  ∀ c x y z:X,
    dist x y≤max (dist x c) (dist y c) ∨
    dist x z≤max (dist x c) (dist z c) ∨
    dist y z≤max (dist y c) (dist z c)

lemma NP1.gp1 {X:Type*} [MetricSpace X] (h:NP1 X) : GP1 X := by
  intro c x y z r hx hy hz
  rcases h c x y z with hxy|hxz|hyz
  · exact Or.inl (hxy.trans (max_le hx hy))
  · exact Or.inr (Or.inl (hxz.trans (max_le hx hz)))
  · exact Or.inr (Or.inr (hyz.trans (max_le hy hz)))

/-- The metric expression for points at nonnegative radii on rays. -/
def rayDist {ι:Type*} [DecidableEq ι] (i j:ι) (x y:ℝ) : ℝ :=
  if i=j then |x-y| else max x y

lemma rayDist_le_max {ι:Type*} [DecidableEq ι] (i j:ι) {x y:ℝ}
    (hx:0≤x) (hy:0≤y) : rayDist i j x y≤max x y := by
  unfold rayDist
  split_ifs
  · apply abs_le.mpr
    constructor
    · linarith [le_max_right x y]
    · linarith [le_max_left x y]
  · exact le_rfl

/-- Points beyond the center on its ray form the first class. Two points
of this class satisfy the Nagata pair inequality. -/
lemma ray_pair_beyond {ι:Type*} [DecidableEq ι] {c i j:ι} {a x y:ℝ}
    (hx:i=c ∧ a<x) (hy:j=c ∧ a<y) :
    rayDist i j x y≤max (rayDist i c x a) (rayDist j c y a) := by
  have hxi:=hx.1
  have hyi:=hy.1
  subst i; subst j
  simp [rayDist,abs_of_pos (sub_pos.mpr hx.2),abs_of_pos (sub_pos.mpr hy.2)]
  rcases le_total x y with hxy|hyx
  · right; rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; linarith [hx.2]
  · left; rw [abs_of_nonneg (sub_nonneg.mpr hyx)]; linarith [hy.2]

/-- All other points form the second class; each pair again satisfies
the Nagata pair inequality. -/
lemma ray_pair_other {ι:Type*} [DecidableEq ι] {c i j:ι} {a x y:ℝ}
    (hxa:0≤x) (hya:0≤y) (hx:¬(i=c ∧ a<x)) (hy:¬(j=c ∧ a<y)) :
    rayDist i j x y≤max (rayDist i c x a) (rayDist j c y a) := by
  by_cases hi:i=c
  · have hxle : x≤a := le_of_not_gt (fun h=>hx ⟨hi,h⟩)
    by_cases hj:j=c
    · have hyle : y≤a := le_of_not_gt (fun h=>hy ⟨hj,h⟩)
      subst i; subst j
      simp [rayDist,abs_of_nonpos (sub_nonpos.mpr hxle),abs_of_nonpos (sub_nonpos.mpr hyle)]
      rcases le_total x y with hxy|hyx
      · left; rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; linarith
      · right; rw [abs_of_nonneg (sub_nonneg.mpr hyx)]; linarith
    · subst i
      have hne:c≠j:=Ne.symm hj
      simp only [rayDist,if_true,if_neg hj,if_neg hne]
      exact max_le ((hxle.trans (le_max_right y a)).trans (le_max_right _ _))
        ((le_max_left y a).trans (le_max_right _ _))
  · by_cases hj:j=c
    · have hyle : y≤a := le_of_not_gt (fun h=>hy ⟨hj,h⟩)
      subst j
      simp only [rayDist,if_neg hi,if_true]
      exact max_le ((le_max_left x a).trans (le_max_left _ _))
        ((hyle.trans (le_max_right x a)).trans (le_max_left _ _))
    · have H := rayDist_le_max i j hxa hya
      simp only [rayDist,if_neg hi,if_neg hj] at *
      exact H.trans (max_le ((le_max_left x a).trans (le_max_left _ _))
        ((le_max_left y a).trans (le_max_right _ _)))

/-- A two-class coloring about any center, followed by the three-point
pigeonhole principle, proves NP₁ for the ray metric. -/
theorem rayNP {ι:Type*} [DecidableEq ι] (c i j k:ι) {a x y z:ℝ}
    (hx:0≤x) (hy:0≤y) (hz:0≤z) :
    rayDist i j x y≤max (rayDist i c x a) (rayDist j c y a) ∨
    rayDist i k x z≤max (rayDist i c x a) (rayDist k c z a) ∨
    rayDist j k y z≤max (rayDist j c y a) (rayDist k c z a) := by
  by_cases hxi:i=c ∧ a<x
  · by_cases hyj:j=c ∧ a<y
    · exact Or.inl (ray_pair_beyond hxi hyj)
    · by_cases hzk:k=c ∧ a<z
      · exact Or.inr (Or.inl (ray_pair_beyond hxi hzk))
      · exact Or.inr (Or.inr (ray_pair_other hy hz hyj hzk))
  · by_cases hyj:j=c ∧ a<y
    · by_cases hzk:k=c ∧ a<z
      · exact Or.inr (Or.inr (ray_pair_beyond hyj hzk))
      · exact Or.inr (Or.inl (ray_pair_other hx hz hxi hzk))
    · exact Or.inl (ray_pair_other hx hy hxi hyj)

end
end BRZ
