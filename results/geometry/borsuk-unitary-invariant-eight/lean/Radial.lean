import Projector
import Mathlib.Topology.Order.IntermediateValue
open scoped BigOperators
open Set
namespace Borsuk8

theorem projSpec_boundary : Boundary projSpec := by
  refine ⟨projSpec_sorted,?_⟩
  rw [F,proj_energy]
  norm_num [projSpec,show (2:I)≠0 by decide]

theorem radial_boundary {a : Spec} (ha : Admissible a) :
    ∃ b : Spec, Boundary b ∧ ∃ t ∈ Icc (0:ℝ) 1, a = scale t b := by
  by_cases hz : a = 0
  · exact ⟨projSpec,projSpec_boundary,0,by norm_num,by rw [hz]; funext i; simp [scale]⟩
  · have he : 0 < energy a := lt_of_le_of_ne (energy_nonneg a) (Ne.symm (fun h => hz (energy_eq_zero h)))
    let R : ℝ := 1 + (4/3)/energy a
    have hR : 1 ≤ R := by
      have h : 0 ≤ (4/3)/energy a := by positivity
      dsimp [R]; linarith
    have hrp : 0 < R := by linarith
    have hRE : R*energy a = energy a+4/3 := by
      unfold R
      field_simp
    have hRR : R*energy a ≤ R^2*energy a := by
      nlinarith [mul_nonneg (mul_nonneg hrp.le (sub_nonneg.mpr hR)) he.le]
    have hn : 0 ≤ -2*R*a 2 := by
      have hh := min_nonpos ha.1
      exact mul_nonneg (by positivity : 0 ≤ 2*R) (by linarith : 0 ≤ -a 2) |>.trans_eq (by ring)
    let f : ℝ → ℝ := fun r => r^2*energy a-2*r*a 2
    have hf : Continuous f := by unfold f; fun_prop
    have hl : f 1 ≤ 4/3 := by
      have h := ha.2
      unfold F at h
      simpa [f] using h
    have hh : 4/3 ≤ f R := by dsimp [f]; linarith
    obtain ⟨r,hr,hrf⟩ := (intermediate_value_Icc hR hf.continuousOn)
      (show (4/3:ℝ) ∈ Icc (f 1) (f R) from ⟨hl,hh⟩)
    have hpos : 0 < r := by linarith [hr.1]
    refine ⟨scale r a,⟨sorted_scale ha.1 hpos.le,by rw [F_scale]; exact hrf⟩,
      r⁻¹,⟨inv_nonneg.mpr hpos.le,inv_le_one_of_one_le₀ hr.1⟩,?_⟩
    funext i
    unfold scale
    field_simp

theorem K_bound (spectral : SpectralTheorem) (ext : ExtendUnit) : sqBound K 2 := by
  intro A hA B hB
  obtain ⟨a,ha,U,hu,rfl⟩ := spectral A hA.1
  obtain ⟨b,hb,W,hw,rfl⟩ := spectral B hB.1
  obtain ⟨a',ha',t,ht,ea⟩ := radial_boundary ((K_criterion ext ha hu).mp hA)
  obtain ⟨b',hb',r,hr,eb⟩ := radial_boundary ((K_criterion ext hb hw).mp hB)
  rw [sp_dist a b hu hw,ea,eb]
  have hda := boundary_dist ha' hb' (weights_ds hu hw)
  have hsa := (shift_range ⟨ha'.1,ha'.2.le⟩).1
  have hsb := (shift_range ⟨hb'.1,hb'.2.le⟩).1
  have hD : wDist a' b' (weights U W) ≤ 2 := by nlinarith [mul_nonneg hsa hsb]
  exact scale_bound a' b' (weights U W) ht hr
    (by linarith [energy_upper ⟨ha'.1,ha'.2.le⟩])
    (by linarith [energy_upper ⟨hb'.1,hb'.2.le⟩]) hD (by norm_num)

theorem K_diameter (spectral : SpectralTheorem) (ext : ExtendUnit) : SqDiameter K 2 := by
  refine ⟨K_bound spectral ext,fun t ht => ?_⟩
  obtain ⟨A,hA,B,hB,h⟩ := (X_diameter ext).2 t ht
  exact ⟨A,X_sub_K ext hA,B,X_sub_K ext hB,h⟩

theorem K_pair (spectral : SpectralTheorem) (ext : ExtendUnit)
    {A B : Mat} (hA : A ∈ K) (hB : B ∈ K) (h : sq A B = 2) :
    (∃ P ∈ X, sq A P = 2) ∧ (∃ Q ∈ X, sq B Q = 2) ∧ (A ∈ X ∨ B ∈ X) := by
  obtain ⟨a,ha,U,hu,rfl⟩ := spectral A hA.1
  obtain ⟨b,hb,W,hw,rfl⟩ := spectral B hB.1
  have haa := (K_criterion ext ha hu).mp hA
  have hbb := (K_criterion ext hb hw).mp hB
  obtain ⟨a',ha',t,ht,ea⟩ := radial_boundary haa
  obtain ⟨b',hb',r,hr,eb⟩ := radial_boundary hbb
  have hD0 := boundary_dist ha' hb' (weights_ds hu hw)
  have hsa := (shift_range ⟨ha'.1,ha'.2.le⟩).1
  have hsb := (shift_range ⟨hb'.1,hb'.2.le⟩).1
  have hD : wDist a' b' (weights U W) ≤ 2 := by nlinarith [mul_nonneg hsa hsb]
  have hEq : wDist (scale t a') (scale r b') (weights U W)=2 := by
    rw [← ea,← eb,← sp_dist a b hu hw,h]
  have htr : t=1 ∧ r=1 := by
    by_contra! hne
    have hh : t<1 ∨ r<1 := by
      by_cases ht0 : t=1
      · exact Or.inr (lt_of_le_of_ne hr.2 (hne ht0))
      · exact Or.inl (lt_of_le_of_ne ht.2 ht0)
    have hlt := scale_strict a' b' (weights U W) ht hr
      (energy_upper ⟨ha'.1,ha'.2.le⟩) (energy_upper ⟨hb'.1,hb'.2.le⟩) hD hh
    linarith
  have ea' : a = a' := by rw [ea,htr.1]; funext i; simp [scale]
  have eb' : b = b' := by rw [eb,htr.2]; funext i; simp [scale]
  have hz : shift a'=0 ∨ shift b'=0 := by
    rw [ea',eb',sp_dist a' b' hu hw] at h
    have hprod : shift a'*shift b' = 0 := by nlinarith [mul_nonneg hsa hsb]
    exact mul_eq_zero.mp hprod
  refine ⟨(contact_iff ext haa hu).mpr (ea' ▸ ha'), (contact_iff ext hbb hw).mpr (eb' ▸ hb'),?_⟩
  rcases hz with hh | hh
  · left
    rw [ea']
    exact shift_zero_X ha' hu hh
  · right
    rw [eb']
    exact shift_zero_X hb' hw hh

theorem contact_unique (spectral : SpectralTheorem) (ext : ExtendUnit)
    {A : Mat} (hA : A ∈ K) (hn : A ∉ X) (hcontact : ∃ P ∈ X, sq A P = 2) :
    ∃! P : Mat, P ∈ X ∧ sq A P = 2 := by
  obtain ⟨a,ha,U,hu,rfl⟩ := spectral A hA.1
  have haa := (K_criterion ext ha hu).mp hA
  have hb := (contact_iff ext haa hu).mp hcontact
  have hs : 0 < shift a := lt_of_le_of_ne (shift_range haa).1 (Ne.symm (fun h => hn (shift_zero_X hb hu h)))
  have hq := (boundary_data hb).2.2.2.2
  have hz := (boundary_data hb).1
  have hsimple : a 2 < a 1 := by unfold shifted at hq hz; linarith
  have hsimple0 : a 2 < a 0 := lt_of_lt_of_le hsimple ha.1
  refine ⟨point (U 2),⟨point_in_X (frame_unit hu 2),by rw [sp_point_min ext ha hu,hb.2];norm_num⟩,?_⟩
  rintro P ⟨⟨u,hv,rfl⟩,he⟩
  have hsum : ∑ i, ov (U i) u = 1 := by
    simp_rw [ov_symm (U _) u]
    exact (parseval hu u).trans hv
  change sq (sp a U) (point u) = 2 at he
  change point u = point (U 2)
  have e := sp_point_dist ext ha hu hv
  rw [he] at e
  have hF := hb.2
  unfold F at hF
  simp only [Fin.sum_univ_three] at e hsum
  have hmass : (a 0-a 2)*ov (U 0) u+(a 1-a 2)*ov (U 1) u=0 := by
    nlinarith [congrArg (fun t : ℝ => a 2*t) hsum]
  have h0 := mul_nonneg (sub_nonneg.mpr hsimple0.le) (ov_nonneg (U 0) u)
  have h1 := mul_nonneg (sub_nonneg.mpr hsimple.le) (ov_nonneg (U 1) u)
  have z0 : ov (U 0) u=0 := (mul_eq_zero.mp (show (a 0-a 2)*ov (U 0) u=0 by linarith)).resolve_left (by linarith)
  have z1 : ov (U 1) u=0 := (mul_eq_zero.mp (show (a 1-a 2)*ov (U 1) u=0 by linarith)).resolve_left (by linarith)
  have z2 : ov (U 2) u=1 := by linarith
  apply sq_eq_zero
  rw [point_dist ext hv (frame_unit hu 2),ov_symm u (U 2),z2]
  ring

def Complete2 (S : Set Mat) : Prop :=
  S ⊆ V ∧ SqDiameter S 2 ∧ ∀ T : Set Mat, S ⊆ T → T ⊆ V → sqBound T 2 → T ⊆ S

theorem K_unique_completion (spectral : SpectralTheorem) (ext : ExtendUnit) :
    Complete2 K ∧ X ⊆ K ∧ ∀ S : Set Mat, X ⊆ S → Complete2 S → S = K := by
  have hK : Complete2 K := by
    refine ⟨fun A hA => hA.1,K_diameter spectral ext,?_⟩
    intro T hKT hTV hd A hA
    exact ⟨hTV hA,fun B hB => hd A hA B (hKT (X_sub_K ext hB))⟩
  refine ⟨hK,X_sub_K ext,?_⟩
  intro S hXS hS
  have hsK : S ⊆ K := fun A hA => ⟨hS.1 hA,fun B hB => hS.2.1.1 A hA B (hXS hB)⟩
  exact Subset.antisymm hsK (hS.2.2 K hsK hK.1 hK.2.1.1)

theorem Lift_K_gap (_spectral : SpectralTheorem) (ext : ExtendUnit) (overlap : CapOverlap)
    {c : Vec} (hc : unit c) : sqBound (Lift K (Cap c (21/40)) 0) (2-1/3200) := by
  rintro A ⟨⟨a,U⟩,⟨ha,hu,hA,hca⟩,rfl⟩ B ⟨⟨b,W⟩,⟨hb,hw,hB,hcb⟩,rfl⟩
  obtain ⟨a',ha',t,ht,ea⟩ := radial_boundary ((K_criterion ext ha hu).mp hA)
  obtain ⟨b',hb',r,hr,eb⟩ := radial_boundary ((K_criterion ext hb hw).mp hB)
  have hov := overlap (U 0) (W 0) c hca.1 hcb.1 hc hca.2 hcb.2
  change a = scale t a' at ea
  change b = scale r b' at eb
  change sq (sp a U) (sp b W) ≤ 2-1/3200
  rw [sp_dist a b hu hw,ea,eb]
  exact scale_bound a' b' (weights U W) ht hr
    (by linarith [energy_upper ⟨ha'.1,ha'.2.le⟩])
    (by linarith [energy_upper ⟨hb'.1,hb'.2.le⟩])
    (boundary_gap ha' hb' (weights_ds hu hw) hov) (by norm_num)

theorem K_gap_cover (spectral : SpectralTheorem) (ext : ExtendUnit) (caps : PriorCaps)
    (overlap : CapOverlap) :
    ∃ C : Fin 9 → Set Mat, K ⊆ ⋃ i,C i ∧
      (∀ i, IsCompact (C i) ∧ C i ⊆ K ∧ sqBound (C i) (2-1/3200)) := by
  obtain ⟨c,hc,hcover⟩ := caps
  refine ⟨fun i=>Lift K (Cap (c i) (21/40)) 0,
    cap_lift_covers spectral (fun A hA => hA.1) hcover 0,?_⟩
  intro i
  exact ⟨Lift_compact (K_compact spectral ext) (Cap_closed _ _) 0,Lift_subset 0,
    Lift_K_gap spectral ext overlap (hc i)⟩

theorem K_exact_nine (spectral : SpectralTheorem) (ext : ExtendUnit)
    (caps : PriorCaps) (overlap : CapOverlap) (lower : PriorLower) :
    SmallCover K 9 2 ∧ ¬ SmallCover K 8 2 := by
  obtain ⟨C,hC,hb⟩ := K_gap_cover spectral ext caps overlap
  refine ⟨⟨C,hC,fun i => ⟨2-1/3200,by norm_num,(hb i).2.2⟩⟩,?_⟩
  intro hc
  exact lower (cover_subset (X_sub_K ext) hc)

end Borsuk8
