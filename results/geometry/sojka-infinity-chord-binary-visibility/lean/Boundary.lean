import Radial
open Set Metric
open scoped RealInnerProductSpace
namespace SOJ
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The nonunit direction used in Definition 1.5 of the source is handled
explicitly by positive rescaling of the unit ray. -/
theorem reach_nonzero {K : Set E} (hK : Body K) {p : E} (hp : p∈K) {v : E} (hv : v≠0) :
    reach K p v = Icc 0 (rho K p v) := by
  let d := ‖v‖
  let u := (d⁻¹ : ℝ) • v
  have hd : 0 < d := norm_pos_iff.mpr hv
  have hu : ‖u‖=1 := norm_smul_inv_norm hv
  have hvu : d • u = v := by
    dsimp [u]; rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  have hunit := reach_interval hK.compact hK.convex hp hu
  have hne : 0≤rho K p u/d := div_nonneg (rho_mem hK.compact hp hu).1 hd.le
  have he : reach K p v = Icc 0 (rho K p u/d) := by
    ext t
    change (0≤t ∧ p+t • v ∈ K) ↔ _
    rw [← hvu,smul_smul,mem_Icc]
    constructor
    · rintro ⟨ht,hm⟩
      have hh : t*d ∈ reach K p u := ⟨mul_nonneg ht hd.le,hm⟩
      rw [hunit] at hh
      exact ⟨ht,(le_div_iff₀ hd).mpr hh.2⟩
    · rintro ⟨ht,hm⟩
      have hh : t*d ∈ reach K p u := by rw [hunit]; exact ⟨mul_nonneg ht hd.le,(le_div_iff₀ hd).mp hm⟩
      exact ⟨ht,hh.2⟩
  have hr : rho K p v = rho K p u/d := by
    unfold rho at *
    rw [he,csSup_Icc hne]
  rw [hr]
  exact he

theorem reach_nonzero_endpoint {K : Set E} (hK : Body K) {p : E} (hp : p∈K) {v : E} (hv : v≠0) :
    rho K p v ∈ reach K p v := by
  have he := reach_nonzero hK hp hv
  have hz := reach_zero hp v
  rw [he] at hz
  rw [he]
  exact ⟨hz.2,le_rfl⟩

theorem rho_nonunit_all {K : Set E} (hK : Body K) {p : E} (hp : p∈K) {v : E} (hv : v≠0) :
    sSup {t : ℝ | p+t • v ∈ K} = rho K p v := by
  have hR := reach_nonzero hK hp hv
  have hr := reach_nonzero_endpoint hK hp hv
  have hmax : ∀ t : ℝ, p+t • v ∈ K → t≤rho K p v := by
    intro t ht
    by_cases h : 0≤t
    · have hh : t∈reach K p v := ⟨h,ht⟩
      rw [hR] at hh
      exact hh.2
    · exact (le_of_not_ge h).trans hr.1
  apply le_antisymm
  · exact csSup_le ⟨0,by simpa using hp⟩ (fun t ht=>hmax t ht)
  · exact le_csSup ⟨rho K p v,fun t ht=>hmax t ht⟩ hr.2

/-- A nonzero radial vector reaches the boundary exactly at radius one
when the vector itself, rather than its unit normalization, is the direction. -/
theorem boundary_radius_one {K : Set E} (hK : Body K) {p : E} (hp : p∈interior K)
    {v : E} (hv : v≠0) : p+v ∈ frontier K ↔ rho K p v = 1 := by
  have hR := reach_nonzero hK (interior_subset hp) hv
  have hE := reach_nonzero_endpoint hK (interior_subset hp) hv
  constructor
  · intro hx
    rw [frontier,hK.compact.isClosed.closure_eq] at hx
    have hh : (1:ℝ)∈reach K p v := ⟨by norm_num,by simpa using hx.1⟩
    rw [hR] at hh
    by_contra hn
    have hlt : 1 < rho K p v := lt_of_le_of_ne hh.2 (Ne.symm hn)
    let b := (rho K p v)⁻¹
    have hpos : 0<b := inv_pos.mpr (by linarith)
    have hltb : b<1 := (inv_lt_one₀ (by linarith : 0<rho K p v)).2 hlt
    have hh' := hK.convex.combo_interior_closure_mem_interior hp (subset_closure hE.2)
      (sub_pos.mpr hltb) hpos.le (show (1-b)+b=1 by ring)
    have heq : (1-b) • p + b • (p+rho K p v • v)=p+v := by
      rw [smul_add,smul_smul,show b*rho K p v=1 by dsimp [b]; exact inv_mul_cancel₀ (by linarith),one_smul]
      module
    rw [heq] at hh'
    exact hx.2 hh'
  · intro heq
    have hmem : p+v ∈ K := by simpa [heq] using hE.2
    rw [frontier,hK.compact.isClosed.closure_eq]
    refine ⟨hmem,?_⟩
    intro hi
    obtain ⟨r,hr,hbr⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
    let e := r/(2*‖v‖)
    have hn : 0<‖v‖ := norm_pos_iff.mpr hv
    have hepos : 0<e := by dsimp [e]; positivity
    have hnorm : ‖e • v‖ = r/2 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hepos]
      dsimp [e]; field_simp
    have hy : p+(1+e) • v ∈ ball (p+v) r := by
      rw [mem_ball,dist_eq_norm,show p+(1+e) • v-(p+v)=e • v by module,hnorm]
      linarith
    have hh : (1+e)∈reach K p v := ⟨by linarith,hbr hy⟩
    rw [hR,heq] at hh
    linarith [hh.2]

/-- Strict near and far sets exactly as Definition 1.5: use the boundary
vector x-p itself as the radial argument. -/
def strictNear (K : Set E) (p : E) : Set E :=
  {x | x∈frontier K ∧ rho K p (x-p) < rho K p (-(x-p))}
def strictFar (K : Set E) (p : E) : Set E :=
  {x | x∈frontier K ∧ rho K p (x-p) > rho K p (-(x-p))}

/-- With both signs at the same site, the union of strict observations is
the part of the boundary not on its reflected boundary. -/
theorem strict_union {K : Set E} (hK : Body K) {p : E} (hp : p∈interior K) :
    strictNear K p ∪ strictFar K p = frontier K \ reflect p (frontier K) := by
  ext x
  constructor
  · intro hx
    have hb : x∈frontier K := hx.elim And.left And.left
    refine ⟨hb,?_⟩
    intro hbr
    have hn : x-p≠0 := by
      intro hz
      have he := sub_eq_zero.mp hz
      subst x
      exact hb.2 hp
    have h1 : rho K p (x-p)=1 := (boundary_radius_one hK hp hn).mp (by simpa using hb)
    have h2 : rho K p (-(x-p))=1 := (boundary_radius_one hK hp (neg_ne_zero.mpr hn)).mp
      (show p+ -(x-p) ∈ frontier K by rwa [show p+ -(x-p)=p+p-x by abel])
    rcases hx with hx|hx
    · have hh := hx.2
      rw [h1,h2] at hh; linarith
    · have hh := hx.2
      rw [h1,h2] at hh; linarith
  · rintro ⟨hb,hbr⟩
    have hn : x-p≠0 := by
      intro hz
      have he := sub_eq_zero.mp hz
      subst x
      exact hb.2 hp
    have h1 : rho K p (x-p)=1 := (boundary_radius_one hK hp hn).mp (by simpa using hb)
    have hn2 : rho K p (-(x-p))≠1 := by
      intro he
      have hh := (boundary_radius_one hK hp (neg_ne_zero.mpr hn)).mpr he
      rw [show p+ -(x-p)=p+p-x by abel] at hh
      exact hbr hh
    rcases lt_or_gt_of_ne hn2 with hlt|hgt
    · exact Or.inr ⟨hb,by rw [h1]; exact hlt⟩
    · exact Or.inl ⟨hb,by rw [h1]; exact hgt⟩

end SOJ
