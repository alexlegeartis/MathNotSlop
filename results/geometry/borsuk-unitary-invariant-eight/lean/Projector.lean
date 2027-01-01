import Covers
import CompletionScalar
open scoped BigOperators
open Set
namespace Borsuk8

theorem proj_energy : energy projSpec = 2/3 := by
  norm_num [energy,projSpec,Fin.sum_univ_three,show (2:I) ≠ 0 by decide]

theorem mass_proj {a : Spec} (ha : Sorted a) {w : Wgt} (hw : DS w) :
    mass a projSpec w = ∑ i, a i*w i 0 := by
  have r0 := hw.2.1 0
  have r1 := hw.2.1 1
  have r2 := hw.2.1 2
  simp only [Fin.sum_univ_three] at r0 r1 r2
  have ht := ha.2.2
  simp [mass,projSpec,Fin.sum_univ_three,show (2:I) ≠ 0 by decide]
  linear_combination -(a 0/3)*r0-(a 1/3)*r1-(a 2/3)*r2-ht/3

theorem min_mass_proj {a : Spec} (ha : Sorted a) {w : Wgt} (hw : DS w) :
    a 2 ≤ mass a projSpec w := by
  rw [mass_proj ha hw]
  have c := hw.2.2 0
  simp only [Fin.sum_univ_three] at c ⊢
  have h0 := mul_le_mul_of_nonneg_right (show a 2 ≤ a 0 by linarith [ha.1,ha.2.1]) (hw.1 0 0)
  have h1 := mul_le_mul_of_nonneg_right ha.2.1 (hw.1 1 0)
  nlinarith [congrArg (fun t : ℝ => a 2*t) c]

theorem sp_point_dist (ext : ExtendUnit) {a : Spec} (ha : Sorted a) {U : Mat}
    (hu : Frame U) {u : Vec} (hv : unit u) :
    sq (sp a U) (point u) = energy a+2/3-2*(∑ i, a i*ov (U i) u) := by
  obtain ⟨W,hw,e⟩ := ext u hv
  rw [← e,point_sp hw,sp_dist a projSpec hu hw,wDist,proj_energy,mass_proj ha (weights_ds hu hw)]
  rfl

theorem sp_point_upper (ext : ExtendUnit) {a : Spec} (ha : Sorted a) {U : Mat}
    (hu : Frame U) {u : Vec} (hv : unit u) :
    sq (sp a U) (point u) ≤ F a + 2/3 := by
  obtain ⟨W,hw,e⟩ := ext u hv
  rw [← e,point_sp hw,sp_dist a projSpec hu hw,wDist,proj_energy,F]
  linarith [min_mass_proj ha (weights_ds hu hw)]

theorem sp_point_min (ext : ExtendUnit) {a : Spec} (ha : Sorted a) {U : Mat} (hu : Frame U) :
    sq (sp a U) (point (U 2)) = F a+2/3 := by
  rw [sp_point_dist ext ha hu (frame_unit hu 2),F]
  simp [ov_frame hu]
  ring

theorem point_in_X {u : Vec} (hu : unit u) : point u ∈ X := ⟨u,hu,rfl⟩

theorem point_in_V (ext : ExtendUnit) {u : Vec} (hu : unit u) : point u ∈ V := by
  obtain ⟨U,hU,rfl⟩ := ext u hu
  rw [point_sp hU]
  exact sp_memV projSpec hU projSpec_sorted

theorem X_subset_V (ext : ExtendUnit) : X ⊆ V := by
  rintro A ⟨u,hu,rfl⟩
  exact point_in_V ext hu

theorem point_dist (ext : ExtendUnit) {u v : Vec} (hu : unit u) (hv : unit v) :
    sq (point u) (point v) = 2-2*ov u v := by
  obtain ⟨U,hU,e⟩ := ext u hu
  obtain ⟨W,hW,f⟩ := ext v hv
  rw [← e,← f,point_sp hU,point_sp hW,sp_dist projSpec projSpec hU hW,wDist,
    proj_energy,mass_proj projSpec_sorted (weights_ds hU hW)]
  have he := (weights_ds hU hW).2.2 0
  simp [Fin.sum_univ_three,projSpec,weights,show (2:I) ≠ 0 by decide] at he ⊢
  linarith

theorem X_bound (ext : ExtendUnit) : sqBound X 2 := by
  rintro A ⟨u,hu,rfl⟩ B ⟨v,hv,rfl⟩
  change sq (point u) (point v) ≤ 2
  rw [point_dist ext hu hv]
  linarith [ov_nonneg u v]

theorem frame_ex (ext : ExtendUnit) : ∃ U : Mat, Frame U := by
  let e : Vec := fun i => if i=0 then 1 else 0
  have hu : unit e := by
    norm_num [unit,ns,e,Fin.sum_univ_three,show (2:I) ≠ 0 by decide]
  obtain ⟨U,hU,_⟩ := ext e hu
  exact ⟨U,hU⟩

theorem X_diameter (ext : ExtendUnit) : SqDiameter X 2 := by
  refine ⟨X_bound ext,fun t ht => ?_⟩
  obtain ⟨U,hU⟩ := frame_ex ext
  refine ⟨point (U 0),point_in_X (frame_unit hU 0),point (U 1),point_in_X (frame_unit hU 1),?_⟩
  rw [point_dist ext (frame_unit hU 0) (frame_unit hU 1),ov_frame hU]
  norm_num
  exact ht

theorem X_sub_K (ext : ExtendUnit) : X ⊆ K := by
  intro A hA
  exact ⟨X_subset_V ext hA, fun B hB => X_bound ext A hA B hB⟩

theorem K_criterion (ext : ExtendUnit) {a : Spec} (ha : Sorted a) {U : Mat}
    (hu : Frame U) : sp a U ∈ K ↔ Admissible a := by
  constructor
  · intro h
    have e := h.2 _ (point_in_X (frame_unit hu 2))
    rw [sp_point_min ext ha hu] at e
    exact ⟨ha,by linarith⟩
  · intro h
    refine ⟨sp_memV a hu ha,?_⟩
    rintro B ⟨v,hv,rfl⟩
    change sq (sp a U) (point v) ≤ 2
    linarith [sp_point_upper ext ha hu hv,h.2]

theorem contact_iff (ext : ExtendUnit) {a : Spec} (ha : Admissible a) {U : Mat} (hu : Frame U) :
    (∃ B ∈ X, sq (sp a U) B = 2) ↔ Boundary a := by
  constructor
  · rintro ⟨B,⟨u,hv,rfl⟩,h⟩
    change sq (sp a U) (point u) = 2 at h
    exact ⟨ha.1,by linarith [sp_point_upper ext ha.1 hu hv,ha.2]⟩
  · intro h
    exact ⟨point (U 2),point_in_X (frame_unit hu 2),by rw [sp_point_min ext ha.1 hu,h.2]; norm_num⟩

theorem shift_zero_X {a : Spec} (ha : Boundary a) {U : Mat} (hu : Frame U) (hs : shift a = 0) :
    sp a U ∈ X := by
  obtain ⟨h0,h1,h2⟩ := shift_zero_spec ha hs
  have e : a = projSpec := by
    funext i
    fin_cases i
    · change a 0 = projSpec 0
      norm_num [projSpec] at *
      exact h0
    · change a 1 = projSpec 1
      norm_num [projSpec] at *
      exact h1
    · change a 2 = projSpec 2
      norm_num [projSpec,show (2:I)≠0 by decide] at *
      exact h2
  rw [e,← point_sp hu]
  exact point_in_X (frame_unit hu 0)

theorem K_closed : IsClosed K := by
  have h : IsClosed {A : Mat | ∀ B ∈ X, sq A B ≤ 2} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun B => isClosed_iInter (fun hB : B ∈ X =>
      isClosed_le (sq_cont_left B) continuous_const))
  exact V_closed.inter h

theorem K_energy_bound (spectral : SpectralTheorem) (ext : ExtendUnit) {A : Mat} (hA : A ∈ K) :
    sqN A ≤ 2/3 := by
  obtain ⟨a,ha,U,hu,rfl⟩ := spectral A hA.1
  rw [sp_norm a hu]
  exact energy_upper ((K_criterion ext ha hu).mp hA)

theorem K_compact (spectral : SpectralTheorem) (ext : ExtendUnit) : IsCompact K := by
  apply (isCompact_univ_pi (fun i : I => isCompact_univ_pi (fun j : I =>
    isCompact_closedBall (0 : ℂ) 1))).of_isClosed_subset K_closed
  intro A hA i _ j _
  have hh := (sq_coord_le A 0 i j).trans (K_energy_bound spectral ext hA)
  simp only [Pi.zero_apply,sub_zero,Complex.normSq_eq_norm_sq] at hh
  have : ‖A i j‖ ≤ 1 := by nlinarith [norm_nonneg (A i j)]
  simpa [Metric.mem_closedBall,dist_zero_right] using this

end Borsuk8
