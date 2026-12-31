import VectorScope
open Set Function MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology Pointwise BigOperators
namespace BF
noncomputable section

-- Literal Remark 2: for every nonzero vector, every symmetry point, and the
-- maximizing parallel section, the ratio of rooted section volumes is ≥ 2/3.
-- An adapted chart with that normal always exists, and chartRatio_independent
-- proves invariance under the choice of chart. IsSourceMax is the actual max.
def BelloniFreundRemark2 : Prop :=
  ∀ (m d : ℕ),0<m+d → ∀ (K : Set (Space m d)),Body K →
    ∀ (p : Space m d),SymmetryPoint K p → ∀ (v : Space m d),v≠0 →
    ∀ (e : Space m d≃L[ℝ]Space m d),IsChart (dotDirection m d v) e →
    ∀ y,IsSourceMax K (dotDirection m d v) e y →
      2/3≤rootSection m d (e ⁻¹' K) (dotDirection m d v p)/
          rootSection m d (e ⁻¹' K) (dotDirection m d v y)

theorem belloni_freund_remark2_false : ¬BelloniFreundRemark2 := by
  intro h
  obtain ⟨K,p,y,hn,hK,hpoly,hα,hp,hu,hy,hpos,hm,hr⟩ := original_counterexample
  let v := unitS 4 4
  have hv : v≠0 := by intro hv; have hh := congrArg Prod.snd hv; norm_num [v,unitS] at hh
  let e := ContinuousLinearEquiv.refl ℝ (Space 4 4)
  have he : IsChart (dotDirection 4 4 v) e := by unfold v; rw [dot_unitS]; exact identity_chart 4 4
  have hs : IsSourceMax K (dotDirection 4 4 v) e y := by
    unfold v; rw [dot_unitS]
    exact ⟨hy,hm⟩
  have hh := h 4 4 (by norm_num) K hK p hp v hv e he y hs
  change 2/3≤rootSection 4 4 (e ⁻¹' K) (dotDirection 4 4 v p)/rootSection 4 4 (e ⁻¹' K) (dotDirection 4 4 v y) at hh
  unfold v at hh
  rw [dot_unitS] at hh
  change 2/3≤rootSection 4 4 K p.2/rootSection 4 4 K y.2 at hh
  exact not_lt_of_ge hh hr

-- Companion theorem (1), with the original constraints m,k≥2, mα≥1 and
-- ε>0. Our indices are m and d=k−1. The source max is explicitly attained.
theorem prescribed_section_family {α ε : ℝ} (hα : 0<α) (hα1 : α<1) (hε : 0<ε)
    {m d : ℕ} (hm : 2≤m) (hd : 1≤d) (hma : 1≤(m:ℝ)*α) :
    ∃ (K : Set (Space m d)) (y : Space m d),
      Module.finrank ℝ (Space m d)=m+d+1 ∧ Body K ∧ Polytope K ∧ sym K=α ∧
      (∀ p,SymmetryPoint K p ↔ p=0) ∧ y∈K ∧ 0<rootSection m d K y.2 ∧
      (∀ z∈K,rootSection m d K z.2≤rootSection m d K y.2) ∧
      rootSection m d K 0/rootSection m d K y.2≤(1+ε)*(2*α/(1+α))^((d:ℝ)/((m+d:ℕ):ℝ)) := by
  obtain ⟨K,hK,hpoly,huni,hr⟩ := polytope_section_bound hα hα1.le hε hm hd hma
  obtain ⟨hs,hu⟩ := unique_symmetryPoint hK huni
  obtain ⟨y,hy,hmax,hmx⟩ := rooted_max_attained (by omega : 0<m+d) hK
  have hp := rootMax_pos hK
  rw [hmax] at hp
  unfold ratio at hr
  rw [hmax] at hr
  exact ⟨K,y,ambient_finrank m d,hK,hpoly,hs,hu,hy,hp,hmx,hr⟩

theorem prescribed_rational_section_family {α ε : ℝ} (hα : 0<α) (hα1 : α<1) (hε : 0<ε)
    (hra : RatReal α) (hre : RatReal ε) {m d : ℕ} (hm : 2≤m) (hd : 1≤d) (hma : 1≤(m:ℝ)*α) :
    ∃ (K : Set (Space m d)) (y : Space m d),
      Module.finrank ℝ (Space m d)=m+d+1 ∧ Body K ∧ RationalPolytope K ∧ sym K=α ∧
      (∀ p,SymmetryPoint K p ↔ p=0) ∧ y∈K ∧ 0<rootSection m d K y.2 ∧
      (∀ z∈K,rootSection m d K z.2≤rootSection m d K y.2) ∧
      rootSection m d K 0/rootSection m d K y.2≤(1+ε)*(2*α/(1+α))^((d:ℝ)/((m+d:ℕ):ℝ)) := by
  obtain ⟨K,hK,hpoly,huni,hr⟩ := rational_polytope_section_bound hα hα1.le hε hra hre hm hd hma
  obtain ⟨hs,hu⟩ := unique_symmetryPoint hK huni
  obtain ⟨y,hy,hmax,hmx⟩ := rooted_max_attained (by omega : 0<m+d) hK
  have hp := rootMax_pos hK
  rw [hmax] at hp
  unfold ratio at hr
  rw [hmax] at hr
  exact ⟨K,y,ambient_finrank m d,hK,hpoly,hs,hu,hy,hp,hmx,hr⟩

-- All-direction quantitative corollary, with the published earlier theorem
-- explicitly a typed input. This is the only external theorem in the packet.
theorem full_prescribed_symmetry_infimum (prior : BelloniFreundThm3) :
    ∀ α : ℝ,0<α → α≤1 →
      sInf (SourceRatios α true)=2*α/(1+α) ∧
      sInf (SourceRatios α false)=2*α/(1+α) := by
  intro α ha ha1
  exact ⟨source_sharp_inf prior ha ha1 true,source_sharp_inf prior ha ha1 false⟩

-- Exact original and principal companion declarations, with audit output:
#check BelloniFreundRemark2
#check BelloniFreundThm3
#check belloni_freund_remark2_false
#check original_counterexample
#check prescribed_section_family
#check prescribed_rational_section_family
#check full_prescribed_symmetry_infimum
#check source_α_one
#check source_universal_inf
#check chart_ratio_independent
#check projections_not_full_large
#print axioms belloni_freund_remark2_false
#print axioms original_counterexample
#print axioms prescribed_section_family
#print axioms prescribed_rational_section_family
#print axioms full_prescribed_symmetry_infimum
#print axioms source_α_one
#print axioms source_universal_inf
#print axioms chart_ratio_independent
#print axioms projections_not_full_large
end
end BF
