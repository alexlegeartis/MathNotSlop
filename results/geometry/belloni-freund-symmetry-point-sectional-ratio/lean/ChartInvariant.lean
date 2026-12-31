import Directions
open Set Function MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology Pointwise BigOperators
namespace BF
noncomputable section

-- The change of chart between two coordinates for the same nonzero functional
-- fixes the last coordinate. Its restriction to the horizontal subspace is an
-- invertible linear map independent of the height.
def PreservesHeight {m d : ℕ} (g : Space m d≃L[ℝ]Space m d) : Prop := ∀ p,(g p).2=p.2

theorem inv_preserves_height {m d : ℕ} {g : Space m d≃L[ℝ]Space m d}
    (hg : PreservesHeight g) : PreservesHeight g.symm := by
  intro p
  simpa using (hg (g.symm p)).symm

theorem horizontal_at_zero {m d : ℕ} {g : Space m d≃L[ℝ]Space m d}
    (hg : PreservesHeight g) (x : H m d) : g (x,0)=((g (x,0)).1,0) := by
  apply Prod.ext
  · rfl
  · exact hg _

def horizontalEquiv {m d : ℕ} (g : Space m d≃L[ℝ]Space m d) (hg : PreservesHeight g) :
    H m d≃ₗ[ℝ]H m d where
  toFun x := (g (x,0)).1
  invFun x := (g.symm (x,0)).1
  left_inv x := by
    change (g.symm ((g (x,0)).1,0)).1=x
    rw [←horizontal_at_zero hg x,g.symm_apply_apply]
  right_inv x := by
    change (g ((g.symm (x,0)).1,0)).1=x
    rw [←horizontal_at_zero (inv_preserves_height hg) x,g.apply_symm_apply]
  map_add' x y := by
    change (g (x+y,0)).1=(g (x,0)).1+(g (y,0)).1
    rw [show (x+y,(0:ℝ))=(x,0)+(y,0) by simp,map_add]; rfl
  map_smul' c x := by
    change (g (c•x,0)).1=c•(g (x,0)).1
    rw [show (c•x,(0:ℝ))=c•(x,0) by simp,map_smul]; rfl

theorem shear_formula {m d : ℕ} {g : Space m d≃L[ℝ]Space m d}
    (hg : PreservesHeight g) (x : H m d) (s : ℝ) :
    g (x,s)=(horizontalEquiv g hg x+s•(g (0,1)).1,s) := by
  have he : (x,s)=(x,0)+s•(0,1) := by apply Prod.ext <;> simp
  apply Prod.ext
  · change (g (x,s)).1=(g (x,0)).1+s•(g (0,1)).1
    calc
      _ = (g ((x,0)+s•(0,1))).1 := congrArg (fun p=>(g p).1) he
      _ = _ := by rw [map_add,map_smul]; rfl
  · exact hg _

theorem chart_transition_preserves {m d : ℕ} {v : Space m d→ₗ[ℝ]ℝ}
    {e f : Space m d≃L[ℝ]Space m d} (he : IsChart v e) (hf : IsChart v f) :
    PreservesHeight (f.trans e.symm) := by
  intro p
  change (e.symm (f p)).2=p.2
  rw [symm_height he,hf]

-- Translation and the same horizontal linear map relate every pair of slices
-- at the same actual height. Hence the Jacobian factor is independent of s.
theorem chart_slice_image {m d : ℕ} {v : Space m d→ₗ[ℝ]ℝ}
    {e f : Space m d≃L[ℝ]Space m d} (he : IsChart v e) (hf : IsChart v f)
    (K : Set (Space m d)) (s : ℝ) :
    let g := f.trans e.symm
    let L := (horizontalEquiv g (chart_transition_preserves he hf)).toContinuousLinearEquiv
    let b := (g (0,1)).1
    slice (e ⁻¹' K) s=(fun x=>x+s•b) '' (L '' slice (f ⁻¹' K) s) := by
  let g := f.trans e.symm
  have hg : PreservesHeight g := chart_transition_preserves he hf
  let L := (horizontalEquiv g hg).toContinuousLinearEquiv
  let b := (g (0,1)).1
  change slice (e ⁻¹' K) s=(fun x=>x+s•b) '' (L '' slice (f ⁻¹' K) s)
  have heq : ∀ x : H m d,g (x,s)=(L x+s•b,s) := fun x=>shear_formula hg x s
  ext y; constructor
  · intro hy
    let p := g.symm (y,s)
    have hp : p.2=s := inv_preserves_height hg (y,s)
    have hpp : g (p.1,s)=(y,s) := by
      calc
        _ = g p := by congr 1; exact Prod.ext rfl hp.symm
        _ = (y,s) := g.apply_symm_apply (y,s)
    have hpy := congrArg Prod.fst ((heq p.1).symm.trans hpp)
    have hmem : p.1∈slice (f ⁻¹' K) s := by
      change f (p.1,s)∈K
      have he' : f (p.1,s)=e (y,s) := by
        have hh := congrArg e hpp
        simpa [g] using hh
      rw [he']; exact hy
    exact ⟨L p.1,⟨p.1,hmem,rfl⟩,hpy⟩
  · rintro ⟨q,⟨x,hx,rfl⟩,rfl⟩
    change e (L x+s•b,s)∈K
    rw [←heq x]
    change e (e.symm (f (x,s)))∈K
    rw [e.apply_symm_apply]
    exact hx

theorem chart_vol_factor {m d : ℕ} {v : Space m d→ₗ[ℝ]ℝ}
    {e f : Space m d≃L[ℝ]Space m d} (he : IsChart v e) (hf : IsChart v f)
    (K : Set (Space m d)) :
    ∃ c : ℝ,0<c ∧ ∀ s,vol (slice (e ⁻¹' K) s)=c*vol (slice (f ⁻¹' K) s) := by
  let g := f.trans e.symm
  let L := (horizontalEquiv g (chart_transition_preserves he hf)).toContinuousLinearEquiv
  let b := (g (0,1)).1
  let c := |LinearMap.det (L : H m d→ₗ[ℝ]H m d)|
  have hc : 0<c := by
    unfold c
    exact abs_pos.mpr (IsUnit.ne_zero L.toLinearEquiv.isUnit_det')
  refine ⟨c,hc,fun s=>?_⟩
  have hh := chart_slice_image he hf K s
  change slice (e ⁻¹' K) s=(fun x=>x+s•b) '' (L '' slice (f ⁻¹' K) s) at hh
  unfold vol Measure.real
  rw [hh,image_add_right,measure_preimage_add_right,addHaar_image_continuousLinearEquiv,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le]

theorem root_scale_sup {m d : ℕ} {K₁ K₂ : Set (Space m d)}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) {c : ℝ} (hc : 0<c)
    (h : ∀ s,rootSection m d K₁ s=c*rootSection m d K₂ s) :
    rootMax m d K₁=c*rootMax m d K₂ := by
  apply le_antisymm
  · apply csSup_le (range_nonempty _)
    rintro r ⟨s,rfl⟩
    rw [h]; exact mul_le_mul_of_nonneg_left (root_le_max hK₂ s) hc.le
  · have hh : rootMax m d K₂≤rootMax m d K₁/c := by
      apply csSup_le (range_nonempty _)
      rintro r ⟨s,rfl⟩
      apply (le_div_iff₀ hc).mpr
      rw [mul_comm,←h]
      exact root_le_max hK₁ s
    simpa [mul_comm c] using (le_div_iff₀ hc).mp hh

theorem chart_ratio_independent {m d : ℕ} {v : Space m d→ₗ[ℝ]ℝ}
    {e f : Space m d≃L[ℝ]Space m d} (he : IsChart v e) (hf : IsChart v f)
    {K : Set (Space m d)} (hK : Body K) (p : Space m d) :
    chartRatio K e p=chartRatio K f p := by
  obtain ⟨c,hc,hh⟩ := chart_vol_factor he hf K
  let a := c^(1/((m+d:ℕ):ℝ))
  have ha : 0<a := Real.rpow_pos_of_pos hc _
  have hs : ∀ s,rootSection m d (e ⁻¹' K) s=a*rootSection m d (f ⁻¹' K) s := by
    intro s
    unfold rootSection a
    rw [hh,Real.mul_rpow hc.le (vol_nonneg _)]
  have hm := root_scale_sup (pullback_body hK e).1 (pullback_body hK f).1 ha hs
  unfold chartRatio ratio
  rw [symm_height he,symm_height hf,hs,hm]
  field_simp [ha.ne', (rootMax_pos (pullback_body hK f)).ne']

#print axioms chart_slice_image
#print axioms chart_vol_factor
#print axioms chart_ratio_independent
end
end BF
