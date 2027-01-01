import RenormMain
open Set Metric
open scoped ENNReal ContDiff NNReal
namespace BG
noncomputable section

def oldLin : RH→ₗ[ℝ] H := ⟨⟨old,old_add⟩,old_smul⟩
def newLin : H→ₗ[ℝ] RH where
  toFun := new
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma actual_dc_set {C : Set H} (hC : DCSet C) : DCSet (old ⁻¹' C) := by
  obtain ⟨A,B,hA,hB,he⟩ := hC
  refine ⟨old ⁻¹' A,old ⁻¹' B,hA.linear_preimage oldLin,hB.linear_preimage oldLin,?_⟩
  rw [he]; rfl

theorem actual_repr {N : H→ℝ} (h : IsNormFn N) :
    letI : NormedAddCommGroup RH := groupBundle N h
    letI : NormedSpace ℝ RH := spaceBundle N h
    ∀ C : Set H, Continuous old → DCRepresentable C → DCRepresentable (old ⁻¹' C) := by
  letI : NormedAddCommGroup RH := groupBundle N h
  letI : NormedSpace ℝ RH := spaceBundle N h
  intro C hc hr
  let P : RH→L[ℝ] H := ⟨oldLin,hc⟩
  exact dc_repr_preimage P hr

theorem actual_infDist {N : H→ℝ} (h : IsNormFn N) (C : Set H) (hne : C.Nonempty) :
    letI : NormedAddCommGroup RH := groupBundle N h
    ∀ x : RH, infDist x (old ⁻¹' C)=distFn N C (old x) := by
  letI : NormedAddCommGroup RH := groupBundle N h
  intro x
  have hn : (old ⁻¹' C).Nonempty := by
    obtain ⟨z,hz⟩ := hne
    exact ⟨new z,hz⟩
  apply le_antisymm
  · apply le_distFn hne
    intro z hz
    have hh := infDist_le_dist_of_mem (x:=x) (show new z∈old ⁻¹' C from hz)
    rw [dist_eq_norm] at hh
    exact hh
  · apply (le_infDist hn).2
    intro z hz
    have hh := distFn_le h.1 (show old z∈C from hz) (old x)
    rw [dist_eq_norm]
    exact hh

theorem actual_dc_pull {N : H→ℝ} (h : IsNormFn N) {c : ℝ} (hc : 0<c)
    (hu : ∀ x, N x≤c*‖x‖) :
    letI : NormedAddCommGroup RH := groupBundle N h
    letI : NormedSpace ℝ RH := spaceBundle N h
    ∀ F : RH→ℝ, LocalDC F 0 → LocalDC (fun x : H=>F (new x)) 0 := by
  letI : NormedAddCommGroup RH := groupBundle N h
  letI : NormedSpace ℝ RH := spaceBundle N h
  intro F hd
  obtain ⟨r,hr,f,g,hf,hg,he⟩ := hd
  have hsub : ball (0:H) (r/c)⊆newLin ⁻¹' (ball (0:RH) r) := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    change dist (new x) (0:RH)<r
    rw [dist_eq_norm]
    change N (old (new x - 0))<r
    rw [old_sub,old_new,old_zero,sub_zero]
    have hh := (lt_div_iff₀ hc).1 hx
    linarith [hu x]
  refine ⟨r/c,div_pos hr hc,f∘new,g∘new,?_ ,?_ ,?_⟩
  · exact (hf.comp_linearMap newLin).subset hsub (convex_ball _ _)
  · exact (hg.comp_linearMap newLin).subset hsub (convex_ball _ _)
  · intro x hx; exact he _ (hsub hx)

theorem actual_no_dc {N : H→ℝ} (h : IsNormFn N) {c : ℝ} (hc : 0<c) (hu : ∀ x,N x≤c*‖x‖)
    {C : Set H} (hne : C.Nonempty) {α : ℝ}
    (hbad : ¬LocalDC (fun x : H => (distFn N C x)^α) 0) :
    letI : NormedAddCommGroup RH := groupBundle N h
    letI : NormedSpace ℝ RH := spaceBundle N h
    ¬LocalDC (fun x : RH => (infDist x (old ⁻¹' C))^α) 0 := by
  letI : NormedAddCommGroup RH := groupBundle N h
  letI : NormedSpace ℝ RH := spaceBundle N h
  intro hd
  have hh := actual_dc_pull h hc hu _ hd
  have he : (fun x : H => (infDist (new x) (old ⁻¹' C))^α)=(fun x : H => (distFn N C x)^α) := by
    funext x
    rw [actual_infDist h C hne,old_new]
  exact hbad (he ▸ hh)

variable (p : ℝ≥0∞) [Fact (1≤p)]
theorem smooth_example (hp : 1<p.toReal) (hp2 : p.toReal<2)
    (sm : SmoothMaxInput) (asum : AbsoluteSumInput) (aux : AuxiliaryLpSmoothInput) :
    ∃ (N : H→ℝ) (hN : IsNormFn N),
      (∀ x, ‖x‖/R≤N x ∧ N x≤4*‖x‖/R) ∧
      (∀ x≠0, ContDiffAt ℝ ∞ N x) ∧
      letI : NormedAddCommGroup RH := groupBundle N hN
      letI : NormedSpace ℝ RH := spaceBundle N hN
      CompleteSpace RH ∧ UniformConvexSpace RH ∧ UniformSmooth RH ∧ Continuous old ∧ Continuous new ∧
      ∃ C : Set RH, C.Nonempty ∧ IsClosed C ∧ Bornology.IsBounded C ∧ (0:RH)∉C ∧
        DCSet C ∧ DCRepresentable C ∧
        ∀ α : ℝ, 0<α → ¬LocalDC (fun x : RH=>(infDist x C)^α) 0 := by
  obtain ⟨D⟩ := sm
  let g := makeGaps hp hp2
  have hp0 : 0<p.toReal := by linarith
  let N := renorm p D g
  let hN := renorm_isNorm p hp0 D g
  have hb : ∀ x, ‖x‖/R≤N x ∧ N x≤4*‖x‖/R := renorm_bounds p hp0 D g
  have hu : ∀ x, N x≤(4/R)*‖x‖ := by intro x; have hh := (hb x).2; convert hh using 1 <;> ring
  have hc : 0<4/R := by positivity [R_pos]
  obtain ⟨hcomplete,hOld,hNew⟩ := actual_complete N hN R_pos hc (fun x=>(hb x).1) hu
  refine ⟨N,hN,hb,fun x hx=>renorm_smooth p hp0 D g hx,?_⟩
  letI : NormedAddCommGroup RH := groupBundle N hN
  letI : NormedSpace ℝ RH := spaceBundle N hN
  let C := old ⁻¹' hC g
  have hne : C.Nonempty := ⟨new (hpoint g 0),mem_range_self 0⟩
  have hcl : IsClosed C := (hC_closed g).preimage hOld
  have hbound : Bornology.IsBounded C := by
    apply (isBounded_closedBall (x:=(0:RH)) (r:=8/R)).subset
    intro x hx
    change dist x (0:RH)≤8/R
    rw [dist_eq_norm]
    change N (old (x - 0))≤8/R
    rw [old_sub,old_zero,sub_zero]
    obtain ⟨i,hi⟩ := (show old x∈hC g from hx)
    rw [←hi]
    have hh := (hb (hpoint g i)).2
    exact hh.trans (div_le_div_of_nonneg_right (by linarith [hpoint_norm_le g i]) R_pos.le)
  refine ⟨hcomplete,actual_uc N hN (renorm_uc p hp0 D g),
    actual_uniform_smooth N hN (renorm_uniform_smooth p hp D g asum aux),hOld,hNew,C,
    hne,hcl,hbound,hC_no0 g,actual_dc_set (hC_dc g),actual_repr hN _ hOld (hC_repr g),?_⟩
  intro α ha
  exact actual_no_dc hN hc hu (hC_nonempty g) (hilbert_no_dc p hp hp2 D g ha)

end
end BG
