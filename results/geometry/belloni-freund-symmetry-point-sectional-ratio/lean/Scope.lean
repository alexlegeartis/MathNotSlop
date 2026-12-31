import Correction
open Set Function MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology Pointwise BigOperators
namespace BF
noncomputable section

-- The compact full-dimensional coordinate body has positive symmetry.
theorem sym_positive {m d : ℕ} {S : Set (Space m d)} (hS : Body S) : 0<sym S := by
  obtain ⟨p,hp⟩ := hS.2.2
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  obtain ⟨u,hu,hum⟩ := hS.1.exists_isMaxOn (hS.2.2.mono interior_subset) (continuous_const.dist continuous_id).continuousOn
  let R := dist p u+1
  have hR : 0<R := by unfold R; positivity
  let α := ε/(2*R)
  have hα : 0<α := by unfold α; positivity
  have hf : Feasible S p α := by
    refine ⟨hα.le,fun x hx=>?_⟩
    apply hball
    rw [Metric.mem_ball,dist_eq_norm]
    have he : (1+α)•p-α•x-p=α•(p-x) := by module
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hα,←dist_eq_norm]
    have hxu : dist p x≤dist p u := hum hx
    have hxR : dist p x≤R := by unfold R; linarith
    calc
      α*dist p x ≤ α*R := mul_le_mul_of_nonneg_left hxR hα.le
      _ = ε/2 := by unfold α; field_simp
      _ < ε := by linarith
  obtain ⟨q,hq⟩ := sym_global_attained hS
  exact hα.trans_le (hq.2.2 p (interior_subset hp) α hf)

theorem sym_le_one {m d : ℕ} {S : Set (Space m d)} (hS : Body S) : sym S≤1 := by
  obtain ⟨p,hp⟩ := sym_global_attained hS
  exact feasible_le_one hS hp.2.1

-- Bridge between source's unique maximizing point definition and the exact
-- maximal-factor predicate used in construction. These are equivalences.
theorem unique_max_iff {m d : ℕ} {K : Set (Space m d)} (hK : Body K)
    (p : Space m d) (α : ℝ) :
    UniqueSymAt K p α ↔ sym K=α ∧ SymmetryPoint K p ∧ ∀ q,SymmetryPoint K q→q=p := by
  constructor
  · intro h
    have hh := sym_of_max h.1
    refine ⟨hh.1,⟨h.1.1,hh.2.trans hh.1.symm⟩,?_⟩
    intro q hq
    have hqf := (symmetryPoint_iff_max hK q).mp hq
    rw [hh.1] at hqf
    exact h.2 q hq.1 hqf.2.1
  · rintro ⟨hα,hp,hu⟩
    have hm := (symmetryPoint_iff_max hK p).mp hp
    rw [hα] at hm
    refine ⟨hm,fun q hq hf=>?_⟩
    have hmq : MaxSymAt K q α := ⟨hq,hf,hm.2.2⟩
    exact hu q ⟨hq,(sym_of_max hmq).2.trans hα.symm⟩

theorem max_iff_source {m d : ℕ} {K : Set (Space m d)} (hK : Body K)
    (p : Space m d) (α : ℝ) : MaxSymAt K p α ↔ sym K=α ∧ SymmetryPoint K p := by
  constructor
  · intro h; exact ⟨(sym_of_max h).1,⟨h.1,(sym_of_max h).2.trans (sym_of_max h).1.symm⟩⟩
  · rintro ⟨hα,hp⟩; rw [←hα]; exact (symmetryPoint_iff_max hK p).mp hp

-- All n≥2 are present in the product-coordinate representation, and every
-- finite-dimensional real coordinate space is linearly equivalent to it.
theorem dimensions_covered (n : ℕ) (hn : 2≤n) :
    ∃ m d : ℕ,0<m+d ∧ Module.finrank ℝ (Space m d)=n ∧
      Nonempty ((Fin n→ℝ)≃L[ℝ]Space m d) := by
  let m := n-1
  have hm : 0<m+0 := by unfold m; omega
  have hdim : Module.finrank ℝ (Space m 0)=n := by rw [ambient_finrank]; unfold m; omega
  exact ⟨m,0,hm,hdim,⟨(LinearEquiv.ofFinrankEq _ _ (by rw [hdim]; simp [Module.finrank_fintype_fun_eq_card])).toContinuousLinearEquiv⟩⟩

-- The source uses a vector normal v and v^T x. In product standard
-- coordinates the following linear form has those exact dot products.
def dotDirection (m d : ℕ) (v : Space m d) : Space m d→ₗ[ℝ]ℝ :=
  (∑ i : Fin m,(v.1.1 i) • ((LinearMap.proj i : X m→ₗ[ℝ]ℝ).comp (xpart m d))) +
  (∑ j : Fin d,(v.1.2 j) • ((LinearMap.proj j : X d→ₗ[ℝ]ℝ).comp
    ((LinearMap.snd ℝ (X m) (X d)).comp (LinearMap.fst ℝ (H m d) ℝ)))) +
  v.2 • identityDirection m d

theorem dotDirection_apply (m d : ℕ) (v x : Space m d) :
    dotDirection m d v x=(∑ i,v.1.1 i*x.1.1 i)+(∑ j,v.1.2 j*x.1.2 j)+v.2*x.2 := by
  simp [dotDirection,identityDirection,LinearMap.sum_apply]

theorem dotDirection_ne_zero {m d : ℕ} {v : Space m d} (hv : v≠0) : dotDirection m d v≠0 := by
  intro h
  have he := dotDirection_apply m d v v
  rw [h,LinearMap.zero_apply] at he
  have h1 : 0≤∑ i : Fin m,v.1.1 i*v.1.1 i := Finset.sum_nonneg fun i _=>mul_self_nonneg _
  have h2 : 0≤∑ j : Fin d,v.1.2 j*v.1.2 j := Finset.sum_nonneg fun j _=>mul_self_nonneg _
  have h3 : 0≤v.2*v.2 := mul_self_nonneg _
  have hz1 : (∑ i : Fin m,v.1.1 i*v.1.1 i)=0 := by linarith
  have hz2 : (∑ j : Fin d,v.1.2 j*v.1.2 j)=0 := by linarith
  have hz3 : v.2*v.2=0 := by linarith
  apply hv
  apply Prod.ext
  · apply Prod.ext
    · funext i
      have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun k _=>mul_self_nonneg (v.1.1 k))).mp hz1 i (Finset.mem_univ _)
      exact mul_self_eq_zero.mp hh
    · funext j
      have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun k _=>mul_self_nonneg (v.1.2 k))).mp hz2 j (Finset.mem_univ _)
      exact mul_self_eq_zero.mp hh
  · exact mul_self_eq_zero.mp hz3

theorem every_vector_chart {m d : ℕ} {v : Space m d} (hv : v≠0) :
    ∃ e : Space m d≃L[ℝ]Space m d,IsChart (dotDirection m d v) e :=
  exists_chart _ (dotDirection_ne_zero hv)

-- Source ratio with a literal maximizing height witness, not a supremum-only
-- abstraction. It is exactly the same chart ratio defined using rootMax.
def IsSourceMax {m d : ℕ} (K : Set (Space m d)) (v : Space m d→ₗ[ℝ]ℝ)
    (e : Space m d≃L[ℝ]Space m d) (y : Space m d) : Prop :=
  y∈K ∧ ∀ z∈K,rootSection m d (e ⁻¹' K) (v z)≤rootSection m d (e ⁻¹' K) (v y)

theorem literal_source_ratio {m d : ℕ} (hD : 0<m+d) {K : Set (Space m d)} (hK : Body K)
    {v : Space m d→ₗ[ℝ]ℝ} {e : Space m d≃L[ℝ]Space m d} (he : IsChart v e)
    (p y : Space m d) (hy : IsSourceMax K v e y) :
    chartRatio K e p=rootSection m d (e ⁻¹' K) (v p)/rootSection m d (e ⁻¹' K) (v y) := by
  have hy' : e.symm y∈e ⁻¹' K := by simpa using hy.1
  have hm : ∀ z∈e ⁻¹' K,rootSection m d (e ⁻¹' K) z.2≤rootSection m d (e ⁻¹' K) (e.symm y).2 := by
    intro z hz
    have hh := hy.2 (e z) hz
    rwa [he,symm_height he] at *
  have hh := rootMax_eq_of_max hD (pullback_body hK e) hy' hm
  unfold chartRatio ratio
  rw [hh,symm_height he,symm_height he]

theorem source_max_exists {m d : ℕ} (hD : 0<m+d) {K : Set (Space m d)} (hK : Body K)
    {v : Space m d→ₗ[ℝ]ℝ} {e : Space m d≃L[ℝ]Space m d} (he : IsChart v e) :
    ∃ y,IsSourceMax K v e y := by
  obtain ⟨y,hy,_,hm⟩ := direction_max_attained hD hK he
  exact ⟨y,hy,hm⟩

def SourceRatios (α : ℝ) (unique : Bool) : Set ℝ :=
  {r | ∃ m d : ℕ,0<m+d ∧ ∃ (K : Set (Space m d)) (p : Space m d),Body K ∧
    sym K=α ∧ SymmetryPoint K p ∧ (unique=true→∀ q,SymmetryPoint K q→q=p) ∧
    ∃ (v : Space m d→ₗ[ℝ]ℝ) (e : Space m d≃L[ℝ]Space m d) (y : Space m d),
      v≠0 ∧ IsChart v e ∧ IsSourceMax K v e y ∧
      r=rootSection m d (e ⁻¹' K) (v p)/rootSection m d (e ⁻¹' K) (v y)}

theorem source_ratios_eq (α : ℝ) (u : Bool) : SourceRatios α u=DirectionalRatios α u := by
  ext r; constructor
  · rintro ⟨m,d,hD,K,p,hK,hs,hp,hu,v,e,y,hv,he,hy,hr⟩
    have hm : if u then UniqueSymAt K p α else MaxSymAt K p α := by
      cases u
      · exact (max_iff_source hK p α).mpr ⟨hs,hp⟩
      · exact (unique_max_iff hK p α).mpr ⟨hs,hp,hu rfl⟩
    exact ⟨m,d,hD,K,p,hK,hm,v,e,he,hr.trans (literal_source_ratio hD hK he p y hy).symm⟩
  · rintro ⟨m,d,hD,K,p,hK,hp,v,e,he,hr⟩
    have hm : sym K=α ∧ SymmetryPoint K p ∧ (u=true→∀ q,SymmetryPoint K q→q=p) := by
      cases u
      · have hh := (max_iff_source hK p α).mp hp
        exact ⟨hh.1,hh.2,by simp⟩
      · have hh := (unique_max_iff hK p α).mp hp
        exact ⟨hh.1,hh.2.1,fun _=>hh.2.2⟩
    obtain ⟨y,hy⟩ := source_max_exists hD hK he
    exact ⟨m,d,hD,K,p,hK,hm.1,hm.2.1,hm.2.2,v,e,y,chart_nonzero he,he,hy,hr.trans (literal_source_ratio hD hK he p y hy)⟩

-- Literal all-body/all-direction prescribed-alpha sharp infimum, with optional
-- uniqueness, and with an attained denominator as in the original article.
theorem source_sharp_inf (prior : BelloniFreundThm3) {α : ℝ} (ha : 0<α) (ha1 : α≤1) (u : Bool) :
    sInf (SourceRatios α u)=2*α/(1+α) := by
  rw [source_ratios_eq,dir_sharp_inf prior ha ha1]; rfl

theorem source_universal_inf : sInf {r : ℝ | ∃ α,0<α ∧ α≤1 ∧ r∈SourceRatios α false}=0 := by
  have he : {r : ℝ | ∃ α,0<α ∧ α≤1 ∧ r∈SourceRatios α false}=UniversalRatios := by
    ext r; simp only [Set.mem_setOf_eq,UniversalRatios,source_ratios_eq,dir_all_eq]
  rw [he,universal_inf_zero]

theorem source_α_one (prior : BelloniFreundThm3) {m d : ℕ} (hD : 0<m+d)
    {K : Set (Space m d)} (hK : Body K) {p : Space m d} (hp : SymmetryPoint K p)
    (hα : sym K=1) {v : Space m d→ₗ[ℝ]ℝ} {e : Space m d≃L[ℝ]Space m d} (he : IsChart v e) :
    chartRatio K e p=1 := by
  have hh := (max_iff_source hK p 1).mpr ⟨hα,hp⟩
  exact maximal_symmetry_ratio prior hD (pullback_body hK e) ((max_pullback_iff K e p 1).mpr hh)

#print axioms sym_positive
#print axioms dimensions_covered
#print axioms every_vector_chart
#print axioms source_ratios_eq
#print axioms source_sharp_inf
#print axioms source_universal_inf
end
end BF
