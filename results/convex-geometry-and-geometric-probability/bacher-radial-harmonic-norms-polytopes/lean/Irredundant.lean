import Gauge
open scoped BigOperators Real InnerProductSpace
open Set Function Bornology
namespace Bacher
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Irredundant (A : Set H) : Prop := ∀a∈A,∃x,⟪a,x⟫_ℝ=1 ∧ ∀b∈A,b≠a→⟪b,x⟫_ℝ<1

/-- Finite strict inequalities remain strict in both directions of any
sufficiently short perturbation. -/
theorem strict_perturb {A : Set H} (hA : A.Finite) {x : H}
    (hx : ∀a∈A,⟪a,x⟫_ℝ<1) (v : H) : ∃δ>0,∀s : ℝ,|s|<δ→x+s•v∈halfBody A := by
  let O : Set H := ⋂a∈A,{y|⟪a,y⟫_ℝ<1}
  have ho : IsOpen O := hA.isOpen_biInter (fun a _=>isOpen_lt (continuous_const.inner continuous_id) continuous_const)
  have hxo : x∈O := by simpa [O] using hx
  let f : ℝ→H := fun s=>x+s•v
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : (0:ℝ)∈f ⁻¹' O := by simpa [f] using hxo
  obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp (ho.preimage hf) 0 h0
  refine ⟨δ,hδ,fun s hs a ha=>?_⟩
  have H := hb (show s∈Metric.ball 0 δ from by simpa [Metric.mem_ball,Real.dist_eq] using hs)
  change f s∈O at H
  exact ((mem_iInter.mp (mem_iInter.mp H a) ha : ⟪a,f s⟫_ℝ<1)).le

/-- Each essential normal can be read from its halfspace body. This
avoids using a facet-classification theorem as a hidden input. -/
theorem irredundant_subset_of_body_eq {A B : Set H} (hA : A.Finite) (hB : B.Finite)
    (hir : Irredundant A) (he : halfBody A=halfBody B) : A⊆B := by
  intro a ha
  obtain ⟨x,hax,hx⟩ := hir a ha
  have haxA : x∈halfBody A := by
    intro b hb
    by_cases h : b=a
    · simpa [h,hax]
    · exact (hx b hb h).le
  have haxB : x∈halfBody B := he ▸ haxA
  have ha0 : a≠0 := by intro h; rw [h,inner_zero_left] at hax; norm_num at hax
  have han : 0<‖a‖^2 := by positivity
  have hbActive : ∃b∈B,⟪b,x⟫_ℝ=1 := by
    by_contra! hnone
    have H (b : H) (hb : b∈B) : ⟪b,x⟫_ℝ<1 := lt_of_le_of_ne (haxB b hb) (hnone b hb)
    obtain ⟨δ,hδ,hsmall⟩ := strict_perturb hB H a
    have hy : x+(δ/2)•a∈halfBody B := hsmall _ (by rw [abs_of_pos (by linarith : 0<δ/2)]; linarith)
    rw [← he] at hy
    have H := hy a ha
    rw [inner_add_right,real_inner_smul_right,hax,real_inner_self_eq_norm_sq] at H
    nlinarith [mul_pos (show 0<δ/2 by linarith) han]
  obtain ⟨b,hb,hbx⟩ := hbActive
  let c : ℝ := ⟪a,b⟫_ℝ/‖a‖^2
  let v : H := b-c•a
  have hav : ⟪a,v⟫_ℝ=0 := by
    unfold v c; rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp [han.ne'] <;> ring
  obtain ⟨δ,hδ,hsmall⟩ := strict_perturb (hA.sdiff (t:={a})) (fun w hw=>hx w hw.1 hw.2) v
  have hy (s : ℝ) (hs : |s|<δ) : x+s•v∈halfBody A := by
    intro w hw
    by_cases h : w=a
    · rw [h,inner_add_right,real_inner_smul_right,hax,hav,mul_zero,add_zero]
    · exact (hsmall s hs) w ⟨hw,h⟩
  have hplus := hy (δ/2) (by rw [abs_of_pos (by linarith : 0<δ/2)]; linarith)
  have hminus := hy (-(δ/2)) (by rw [abs_neg,abs_of_pos (by linarith : 0<δ/2)]; linarith)
  rw [he] at hplus hminus
  have H1 := hplus b hb
  have H2 := hminus b hb
  rw [inner_add_right,real_inner_smul_right,hbx] at H1 H2
  have hbv : ⟪b,v⟫_ℝ=0 := by
    have hpos : 0<δ/2 := by linarith
    by_contra! H
    rcases lt_or_gt_of_ne H with H|H
    · nlinarith [mul_pos hpos (neg_pos.mpr H)]
    · nlinarith [mul_pos hpos H]
  have HV : ⟪v,v⟫_ℝ=0 := by
    conv_lhs => unfold v
    rw [inner_sub_left,real_inner_smul_left,hbv,hav]; ring
  have hvzero : v=0 := by rwa [inner_self_eq_zero] at HV
  have hba : b=c•a := sub_eq_zero.mp hvzero
  have hc : c=1 := by rw [hba,real_inner_smul_left,hax,mul_one] at hbx; exact hbx
  rw [hc,one_smul] at hba
  exact hba ▸ hb

theorem halfBody_image_isometry (A : Set H) (L : H≃ₗᵢ[ℝ]H) : L '' halfBody A=halfBody (L '' A) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩ _ ⟨a,ha,rfl⟩
    rw [L.inner_map_map]; exact hx a ha
  · intro hy
    refine ⟨L.symm y,fun a ha=>?_,L.apply_symm_apply y⟩
    have H := hy (L a) ⟨a,ha,rfl⟩
    rwa [← L.apply_symm_apply y,L.inner_map_map] at H

theorem irredundant_image (A : Set H) (L : H≃ₗᵢ[ℝ]H) (h : Irredundant A) : Irredundant (L '' A) := by
  rintro a ⟨a,ha,rfl⟩
  obtain ⟨x,hx,hs⟩ := h a ha
  refine ⟨L x,by rw [L.inner_map_map]; exact hx,?_⟩
  rintro _ ⟨b,hb,rfl⟩ hne
  rw [L.inner_map_map]
  exact hs b hb (fun he=>hne (congrArg L he))

theorem normals_isometry_eq {A B : Set H} (hA : A.Finite) (hB : B.Finite)
    (hiA : Irredundant A) (hiB : Irredundant B) (L : H≃ₗᵢ[ℝ]H) (he : L '' halfBody A=halfBody B) : L '' A=B := by
  have H := (halfBody_image_isometry A L).symm.trans he
  exact Subset.antisymm (irredundant_subset_of_body_eq (hA.image _) hB (irredundant_image A L hiA) H)
    (irredundant_subset_of_body_eq hB (hA.image _) hiB H.symm)
end
end Bacher
