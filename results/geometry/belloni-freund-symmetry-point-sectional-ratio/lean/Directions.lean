import SymGeneral
open Set Function MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology Pointwise BigOperators
namespace BF
noncomputable section

-- A genuine linear coordinate system adapted to a prescribed hyperplane.
def splitKer {m d : ℕ} (v : Space m d→ₗ[ℝ]ℝ) (a : Space m d) (ha : v a=1) :
    (v.ker × ℝ) ≃ₗ[ℝ] Space m d where
  toFun p := p.1.val+p.2•a
  invFun x := (⟨x-v x•a,by simp [LinearMap.mem_ker,ha]⟩,v x)
  left_inv p := by
    have hp : v p.1.val=0 := p.1.property
    apply Prod.ext
    · apply Subtype.ext
      simp [hp,ha]
    · simp [hp,ha]
  right_inv x := by simp
  map_add' x y := by change (x.1.val+y.1.val)+(x.2+y.2)•a=_; simp only [add_smul]; abel
  map_smul' c x := by simp [smul_add,smul_smul]

def IsChart {m d : ℕ} (v : Space m d→ₗ[ℝ]ℝ) (e : Space m d≃L[ℝ]Space m d) : Prop :=
  ∀ p,v (e p)=p.2

theorem exists_chart {m d : ℕ} (v : Space m d→ₗ[ℝ]ℝ) (hv : v≠0) :
    ∃ e : Space m d≃L[ℝ]Space m d,IsChart v e := by
  have hn : ∃ x,v x≠0 := by
    by_contra! h
    apply hv
    apply LinearMap.ext; intro x; simpa using h x
  obtain ⟨x,hx⟩ := hn
  let a := (v x)⁻¹•x
  have ha : v a=1 := by simp [a,hx]
  let t := splitKer v a ha
  have hh := t.finrank_eq
  rw [Module.finrank_prod,Module.finrank_self,ambient_finrank] at hh
  let f : H m d≃ₗ[ℝ]v.ker := LinearEquiv.ofFinrankEq _ _ (by rw [section_finrank]; omega)
  let e := ((f.prodCongr (LinearEquiv.refl ℝ ℝ)).trans t).toContinuousLinearEquiv
  refine ⟨e,fun p=>?_⟩
  change v ((f p.1).val+p.2•a)=p.2
  have hf : v (f p.1).val=0 := (f p.1).property
  simp [hf,ha]

theorem chart_nonzero {m d : ℕ} {v : Space m d→ₗ[ℝ]ℝ}
    {e : Space m d≃L[ℝ]Space m d} (he : IsChart v e) : v≠0 := by
  intro h; have h1 := he (0,1); rw [h] at h1; norm_num at h1

theorem symm_height {m d : ℕ} {v : Space m d→ₗ[ℝ]ℝ}
    {e : Space m d≃L[ℝ]Space m d} (he : IsChart v e) (p : Space m d) :
    (e.symm p).2=v p := by
  simpa using (he (e.symm p)).symm

theorem pullback_body {m d : ℕ} {K : Set (Space m d)} (hK : Body K)
    (e : Space m d≃L[ℝ]Space m d) : Body (e ⁻¹' K) := by
  refine ⟨?_,?_,?_⟩
  · rw [←ContinuousLinearEquiv.image_symm_eq_preimage e]
    exact hK.1.image e.symm.continuous
  · intro x hx y hy a b ha hb hab
    change e (a•x+b•y)∈K
    simp only [map_add,map_smul]
    exact hK.2.1 hx hy ha hb hab
  · obtain ⟨p,hp⟩ := hK.2.2
    refine ⟨e.symm p,?_⟩
    apply interior_mono (preimage_mono interior_subset)
    rw [(isOpen_interior.preimage e.continuous).interior_eq]
    simpa using hp

theorem feasible_pullback_iff {m d : ℕ} (K : Set (Space m d))
    (e : Space m d≃L[ℝ]Space m d) (p : Space m d) (β : ℝ) :
    Feasible (e ⁻¹' K) (e.symm p) β ↔ Feasible K p β := by
  constructor
  · rintro ⟨hb,h⟩; refine ⟨hb,fun x hx=>?_⟩
    have he := h (e.symm x) (by simpa using hx)
    change e ((1+β)•e.symm p-β•e.symm x)∈K at he
    simpa using he
  · rintro ⟨hb,h⟩; refine ⟨hb,fun x hx=>?_⟩
    change e ((1+β)•e.symm p-β•x)∈K
    simpa using h (e x) hx

theorem max_pullback_iff {m d : ℕ} (K : Set (Space m d))
    (e : Space m d≃L[ℝ]Space m d) (p : Space m d) (α : ℝ) :
    MaxSymAt (e ⁻¹' K) (e.symm p) α ↔ MaxSymAt K p α := by
  constructor
  · rintro ⟨hp,hf,hm⟩; refine ⟨by simpa using hp,(feasible_pullback_iff K e p α).mp hf,?_⟩
    intro x hx b hb
    exact hm (e.symm x) (by simpa using hx) b ((feasible_pullback_iff K e x b).mpr hb)
  · rintro ⟨hp,hf,hm⟩; refine ⟨by simpa using hp,(feasible_pullback_iff K e p α).mpr hf,?_⟩
    intro x hx b hb
    exact hm (e x) hx b ((feasible_pullback_iff K e (e x) b).mp (by simpa using hb))

theorem unique_pullback_iff {m d : ℕ} (K : Set (Space m d))
    (e : Space m d≃L[ℝ]Space m d) (p : Space m d) (α : ℝ) :
    UniqueSymAt (e ⁻¹' K) (e.symm p) α ↔ UniqueSymAt K p α := by
  constructor
  · rintro ⟨hm,hu⟩; refine ⟨(max_pullback_iff K e p α).mp hm,?_⟩
    intro x hx hf
    exact e.symm.injective (hu _ (by simpa using hx) ((feasible_pullback_iff K e x α).mpr hf))
  · rintro ⟨hm,hu⟩; refine ⟨(max_pullback_iff K e p α).mpr hm,?_⟩
    intro x hx hf
    apply e.injective
    simpa using hu (e x) hx ((feasible_pullback_iff K e (e x) α).mp (by simpa using hf))

def chartRatio {m d : ℕ} (K : Set (Space m d)) (e : Space m d≃L[ℝ]Space m d)
    (p : Space m d) : ℝ := ratio m d (e ⁻¹' K) (e.symm p)

-- All nonzero directions, in any adapted chart, satisfy the same sharp lower bound.
theorem arbitrary_direction_lower (prior : BelloniFreundThm3) {m d : ℕ} (hD : 0<m+d)
    {K : Set (Space m d)} (hK : Body K) {p : Space m d} {α : ℝ} (hp : MaxSymAt K p α)
    (v : Space m d→ₗ[ℝ]ℝ) (hv : v≠0) (e : Space m d≃L[ℝ]Space m d) (he : IsChart v e) :
    lower α≤chartRatio K e p :=
  all_point_lower prior hD (pullback_body hK e) ((max_pullback_iff K e p α).mpr hp)

def identityDirection (m d : ℕ) : Space m d→ₗ[ℝ]ℝ := LinearMap.snd ℝ (H m d) ℝ

theorem identity_chart (m d : ℕ) : IsChart (identityDirection m d) (ContinuousLinearEquiv.refl ℝ (Space m d)) := by
  intro p; rfl

theorem identity_chart_ratio {m d : ℕ} (K : Set (Space m d)) (p : Space m d) :
    chartRatio K (ContinuousLinearEquiv.refl ℝ (Space m d)) p=ratio m d K p := rfl

-- Sets containing the ratios for all nonzero directions, with no restriction
-- on the particular adapted chart used to express the hyperplane volume.
def DirectionalRatios (α : ℝ) (unique : Bool) : Set ℝ :=
  {r | ∃ m d : ℕ,0<m+d ∧ ∃ (K : Set (Space m d)) (p : Space m d),Body K ∧
    (if unique then UniqueSymAt K p α else MaxSymAt K p α) ∧
    ∃ (v : Space m d→ₗ[ℝ]ℝ) (e : Space m d≃L[ℝ]Space m d),IsChart v e ∧ r=chartRatio K e p}

theorem dir_all_eq (α : ℝ) : DirectionalRatios α false=AllRatios α := by
  ext r; constructor
  · rintro ⟨m,d,hD,K,p,hK,hp,v,e,he,rfl⟩
    exact ⟨m,d,hD,e ⁻¹' K,e.symm p,pullback_body hK e,(max_pullback_iff K e p α).mpr hp,rfl⟩
  · rintro ⟨m,d,hD,K,p,hK,hp,rfl⟩
    exact ⟨m,d,hD,K,p,hK,hp,identityDirection m d,ContinuousLinearEquiv.refl ℝ _,identity_chart m d,(identity_chart_ratio K p).symm⟩

theorem dir_unique_eq (α : ℝ) : DirectionalRatios α true=UniqueRatios α := by
  ext r; constructor
  · rintro ⟨m,d,hD,K,p,hK,hp,v,e,he,rfl⟩
    exact ⟨m,d,hD,e ⁻¹' K,e.symm p,pullback_body hK e,(unique_pullback_iff K e p α).mpr hp,rfl⟩
  · rintro ⟨m,d,hD,K,p,hK,hp,rfl⟩
    exact ⟨m,d,hD,K,p,hK,hp,identityDirection m d,ContinuousLinearEquiv.refl ℝ _,identity_chart m d,(identity_chart_ratio K p).symm⟩

theorem dir_sharp_inf (prior : BelloniFreundThm3) {α : ℝ} (ha : 0<α) (ha1 : α≤1) (u : Bool) :
    sInf (DirectionalRatios α u)=lower α := by
  cases u
  · rw [dir_all_eq,all_sharp_inf prior ha ha1]
  · rw [dir_unique_eq,unique_sharp_inf prior ha ha1]

#print axioms exists_chart
#print axioms arbitrary_direction_lower
#print axioms dir_sharp_inf
end
end BF
