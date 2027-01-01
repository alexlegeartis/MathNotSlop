import Local
import Exclusivity
import Witness
open Set Filter Complex
open scoped ComplexConjugate
noncomputable section
namespace Stroethoff
variable (C:CoronaInput) (P:HoffmanInput) (s:Sites)
include C in
lemma every_part (m:M) (hm:Corona m) : Mode (pairPull P m s.F) (pairPull P m s.G) := by
  by_cases ha:m Z=s.a
  · obtain ⟨c,d,e,f⟩ := local1 P s m C hm ha
    exact Or.inl ((mode1_congr e f).2 ⟨add_const_analytic (localH_analytic P m s.ha) c,
      add_const_analytic (sq_analytic (localH_analytic P m s.ha)) d⟩)
  by_cases hb:m Z=s.b
  · obtain ⟨c,d,e,f⟩ := local2 P s m C hm hb
    exact Or.inr (Or.inl ((mode2_congr e f).2 ⟨conj_add_coanalytic (localH_analytic P m s.hb) c,
      conj_sq_coanalytic (localH_analytic P m s.hb) d⟩))
  by_cases hc:m Z=s.c
  · obtain ⟨c,d,e,f⟩ := local3 P s m C hm hc
    exact Or.inr (Or.inr ((mode3_congr e f).2 (linear_mode c d)))
  have H := local_other P s m C hm ha hb hc
  exact Or.inl ⟨const_analytic H.1,const_analytic H.2⟩
lemma nontrivial_part {m:M} {A:HInf} (hn:deriv (localH P m A) 0≠0) : (part m).Nontrivial := by
  have hnc := deriv_nonconst hn
  by_contra H
  have hsub := Set.not_nontrivial_iff.mp H
  apply hnc
  refine ⟨m A,fun z hz=>?_⟩
  have hp : P.L m ⟨z,hz⟩∈part m := by rw [←P.range_eq m]; exact ⟨_,rfl⟩
  have hm : m∈part m := by rw [←P.range_eq m]; exact ⟨dzero,P.center m⟩
  have E := hsub hp hm
  change localH P m A (⟨z,hz⟩:Disk).val=m A
  rw [localH,pull_in,E]
include C in
lemma special_parts :
    ∃ m1 m2 m3:M,
      m1 Z=s.a ∧ m2 Z=s.b ∧ m3 Z=s.c ∧
      Corona m1 ∧ Corona m2 ∧ Corona m3 ∧
      (part m1).Nontrivial ∧ (part m2).Nontrivial ∧ (part m3).Nontrivial ∧
      part m1≠part m2 ∧ part m1≠part m3 ∧ part m2≠part m3 ∧
      E1 (pairPull P m1 s.F) (pairPull P m1 s.G) ∧
      E2 (pairPull P m2 s.F) (pairPull P m2 s.G) ∧
      E3 (pairPull P m3 s.F) (pairPull P m3 s.G) := by
  obtain ⟨m1,hm1,hm1c,h1zero,h1der⟩ := peak_part C P s.ua
  obtain ⟨m2,hm2,hm2c,h2zero,h2der⟩ := peak_part C P s.ub
  obtain ⟨m3,hm3,hm3c,h3zero,h3der⟩ := peak_part C P s.uc
  have h1n : deriv (localH P m1 s.ha) 0≠0 := by
    intro h
    change ‖deriv (localH P m1 s.ha) 0‖=2*Real.exp (-1) at h1der
    rw [h,norm_zero] at h1der
    linarith [Real.exp_pos (-1)]
  have h2n : deriv (localH P m2 s.hb) 0≠0 := by
    intro h
    change ‖deriv (localH P m2 s.hb) 0‖=2*Real.exp (-1) at h2der
    rw [h,norm_zero] at h2der
    linarith [Real.exp_pos (-1)]
  have h3n : deriv (localH P m3 s.hc) 0≠0 := by
    intro h
    change ‖deriv (localH P m3 s.hc) 0‖=2*Real.exp (-1) at h3der
    rw [h,norm_zero] at h3der
    linarith [Real.exp_pos (-1)]
  have h10 : localH P m1 s.ha 0≠0 := by
    change localH P m1 s.ha 0=Complex.exp (-1) at h1zero
    rw [h1zero]; exact Complex.exp_ne_zero _
  have h20 : localH P m2 s.hb 0≠0 := by
    change localH P m2 s.hb 0=Complex.exp (-1) at h2zero
    rw [h2zero]; exact Complex.exp_ne_zero _
  refine ⟨m1,m2,m3,hm1,hm2,hm3,hm1c,hm2c,hm3c,
    nontrivial_part P h1n,nontrivial_part P h2n,nontrivial_part P h3n,
    parts_distinct P C hm1c (by rw [hm1,hm2]; exact s.ab),
    parts_distinct P C hm1c (by rw [hm1,hm3]; exact s.ac),
    parts_distinct P C hm2c (by rw [hm2,hm3]; exact s.bc),?_,?_,?_⟩
  · obtain ⟨c,d,e,f⟩ := local1 P s m1 C hm1c hm1
    exact (E1_congr e f).2 (pattern1 (localH_analytic P m1 s.ha) h1n h10 c d)
  · obtain ⟨c,d,e,f⟩ := local2 P s m2 C hm2c hm2
    exact (E2_congr e f).2 (pattern2 (localH_analytic P m2 s.hb) h2n h20 c d)
  · obtain ⟨c,d,e,f⟩ := local3 P s m3 C hm3c hm3
    exact (E3_congr e f).2 (pattern3 (localH_analytic P m3 s.hc) h3n c d)
end Stroethoff
