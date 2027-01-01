import Extensions
open Set
open scoped BigOperators
namespace Borsuk8

def RelBoundary (S : Set Mat) (A : Mat) : Prop :=
  A ∈ S ∧ ∀ O : Set Mat, IsOpen O → A∈O → ∃ B ∈ O, B∈V ∧ B∉S

def RelInterior (S : Set Mat) (A : Mat) : Prop :=
  A ∈ S ∧ ∃ O : Set Mat, IsOpen O ∧ A∈O ∧ ∀ B∈O, B∈V→B∈S

set_option maxHeartbeats 1000000 in
theorem no_contact_interior {A : Mat} (hA : A ∈ K) (hn : ¬∃ P∈X, sq A P=2) :
    RelInterior K A := by
  let G : Set (Mat×Mat) := {p | sq p.1 p.2 < 2}
  have hg : IsOpen G := isOpen_lt sq_cont continuous_const
  have hh : ({A}:Set Mat) ×ˢ X ⊆ G := by
    rintro ⟨B,P⟩ ⟨eq,hP⟩
    have e : B=A := by simpa using eq
    subst B
    change sq A P < 2
    have h := hA.2 P hP
    exact lt_of_le_of_ne h (fun e => hn ⟨P,hP,e⟩)
  obtain ⟨O,W,hO,hW,hAO,hXW,hOW⟩ := generalized_tube_lemma (s := ({A} : Set Mat)) (t := X) (n := G) isCompact_singleton X_compact hg hh
  refine ⟨hA,O,hO,hAO (by simp),?_⟩
  intro B hB hBV
  refine ⟨hBV,?_⟩
  intro P hP
  have hBP : (B,P) ∈ G := hOW (show (B,P) ∈ O ×ˢ W from ⟨hB,hXW hP⟩)
  exact (show sq B P<2 from hBP).le

theorem contact_relative_boundary (spectral : SpectralTheorem) (ext : ExtendUnit)
    {A : Mat} (hA : A ∈ K) (hc : ∃ P∈X, sq A P=2) : RelBoundary K A := by
  obtain ⟨a,ha,U,hu,rfl⟩ := spectral A hA.1
  have haA := (K_criterion ext ha hu).mp hA
  have hab := (contact_iff ext haA hu).mp hc
  have hEn : 0 < energy a := by
    have n := energy_nonneg a
    by_contra! h
    have e := le_antisymm h n
    have hz := energy_eq_zero e
    rw [hz] at hab
    norm_num [Boundary,F,energy,Sorted] at hab
  refine ⟨hA,fun O hO hAO => ?_⟩
  let f : ℝ → Mat := fun r => sp (scale r a) U
  have hf : Continuous f := by
    have hsc : Continuous (fun r : ℝ => scale r a) := by unfold scale; fun_prop
    exact sp_cont.comp (hsc.prodMk continuous_const)
  have he : f 1 = sp a U := by
    unfold f
    have h : scale 1 a=a := by funext i; simp [scale]
    rw [h]
  have hOpen : IsOpen (f ⁻¹' O) := hO.preimage hf
  have h1 : (1:ℝ) ∈ f ⁻¹' O := by show f 1 ∈ O; rwa [he]
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hOpen 1 h1
  let r := 1+ε/2
  have hr : 1<r := by dsimp [r]; linarith
  have hB : f r ∈ O := by
    apply hball
    rw [Metric.mem_ball,Real.dist_eq]
    have eq : r-1=ε/2 := by dsimp [r]; ring
    rw [eq,abs_of_pos (by linarith)]
    linarith
  have hrs : Sorted (scale r a) := sorted_scale ha (by linarith)
  refine ⟨f r,hB,sp_memV _ hu hrs,?_⟩
  intro hK
  have hF := ((K_criterion ext hrs hu).mp hK).2
  have h0 := hab.2
  rw [F_scale] at hF
  unfold F at h0
  have hpos : 0 < (r^2-1)*energy a := mul_pos (by nlinarith) hEn
  have hn : 0≤(-2*(r-1))*a 2 := mul_nonneg_of_nonpos_of_nonpos (by linarith) (min_nonpos ha)
  nlinarith

theorem boundary_contact_iff (spectral : SpectralTheorem) (ext : ExtendUnit) {A : Mat} :
    RelBoundary K A ↔ A ∈ K ∧ ∃ P∈X, sq A P=2 := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    by_contra! hc
    obtain ⟨_,O,hO,hAO,hsub⟩ := no_contact_interior h.1 (by rintro ⟨P,hP,hE⟩; exact hc P hP hE)
    obtain ⟨B,hB,hBV,hBK⟩ := h.2 O hO hAO
    exact hBK (hsub B hB hBV)
  · rintro ⟨hA,hc⟩
    exact contact_relative_boundary spectral ext hA hc

theorem zero_interior (ext : ExtendUnit) : RelInterior K 0 := by
  obtain ⟨U,hu⟩ := frame_ex ext
  have hz : Sorted 0 := by simp [Sorted]
  have hF : F 0=0 := by simp [F,energy]
  have hA : Admissible 0 := ⟨hz,by rw [hF];norm_num⟩
  have hK := (K_criterion ext hz hu).mpr hA
  have hc : ¬∃ P∈X, sq (sp 0 U) P=2 := by
    intro h
    have hb := (contact_iff ext hA hu).mp h
    have he := hb.2
    rw [hF] at he
    norm_num at he
  have hi := no_contact_interior hK hc
  rwa [sp_zero] at hi

theorem diameter_pair_boundary (spectral : SpectralTheorem) (ext : ExtendUnit)
    {A B : Mat} (hA : A∈K) (hB : B∈K) (h : sq A B=2) :
    RelBoundary K A ∧ RelBoundary K B ∧ (A∈X ∨ B∈X) := by
  obtain ⟨ha,hb,hx⟩ := K_pair spectral ext hA hB h
  exact ⟨contact_relative_boundary spectral ext hA ha,contact_relative_boundary spectral ext hB hb,hx⟩

theorem boundary_partner (spectral : SpectralTheorem) (ext : ExtendUnit)
    {A : Mat} (hA : RelBoundary K A) (hn : A∉X) :
    ∃! P : Mat, P∈X ∧ sq A P=2 :=
  contact_unique spectral ext hA.1 hn ((boundary_contact_iff spectral ext).mp hA).2

end Borsuk8
