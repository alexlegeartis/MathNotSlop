import Degree
import Feasible
open scoped BigOperators ComplexConjugate ENNReal
open MeasureTheory Set
namespace Codiff
noncomputable section

theorem raw_moment (m : ℕ) (μ : Measure Circle) (h : ℕ) (hTail : FourierTail m μ) :
    (∫ z, (rawReal m μ z:ℂ)*(z:ℂ)^(h:ℤ) ∂haarCircle)=momentZ μ (h:ℤ) := by
  let f (i j : Fin (m+1)) (z : Circle) : ℂ :=
    rawA m μ i j*(z:ℂ)^((i.val:ℤ)-j.val+h)
  have he (z : Circle) : (rawReal m μ z:ℂ)*(z:ℂ)^(h:ℤ)=∑ i,∑ j,f i j z := by
    rw [rawReal_eq,raw,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    unfold f
    rw [zpow_add₀ (Circle.coe_ne_zero z),mul_assoc]
  have hi (i j) : Integrable (f i j) haarCircle := (int_monomial haarCircle _).const_mul _
  rw [integral_congr_ae (Filter.Eventually.of_forall he),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j)]
  have E (i j : Fin (m+1)) : (∫ z, f i j z ∂haarCircle)=
      rawA m μ i j * (if (i.val:ℤ)-j.val+h=0 then (1:ℂ) else 0) := by
    unfold f
    rw [integral_const_mul,←momentZ,orth]
  simp_rw [E]
  rw [Finset.sum_eq_single (0:Fin (m+1))]
  · by_cases hh : h≤m
    · let j : Fin (m+1) := ⟨h,by omega⟩
      rw [Finset.sum_eq_single j]
      · simp [j,rawA,Fin.val_zero]
      · intro k hk hkj
        have hne : (h:ℤ)≠k.val := by
          intro H
          apply hkj
          apply Fin.ext
          dsimp [j]
          omega
        have hn : (0:Fin (m+1)).val - (k.val:ℤ) + (h:ℤ) ≠ 0 := by
          simp only [Fin.val_zero,Nat.cast_zero]; omega
        rw [if_neg hn,mul_zero]
      · simp
    · rw [hTail h (by omega)]
      apply Finset.sum_eq_zero
      intro j hj
      have hn : (((0:Fin (m+1)).val:ℤ)-(j.val:ℤ)+(h:ℤ)) ≠ 0 := by
        simp only [Fin.val_zero,Nat.cast_zero]; omega
      rw [if_neg hn,mul_zero]
  · intro i hi hi0
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hj0 : j=0
    · subst j
      have hi' : 0 < i.val := by
        apply Nat.pos_of_ne_zero
        intro H; apply hi0; exact Fin.ext H
      have hn : ((i.val:ℤ)-((0:Fin (m+1)).val:ℤ)+(h:ℤ))≠0 := by
        simp only [Fin.val_zero,Nat.cast_zero]; omega
      rw [if_neg hn,mul_zero]
    · simp [rawA,hi0,hj0]
  · simp

theorem finite_cont_density {p : Circle→ℝ} (hp : Continuous p) :
    IsFiniteMeasure (spectral haarCircle p) :=
  isFiniteMeasure_withDensity_ofReal
    (((hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      : Integrable p haarCircle).hasFiniteIntegral)

theorem signed_to_positive (uq : FourierUnique) {m : ℕ} (μ : Measure Circle) [IsFiniteMeasure μ]
    (H : FourierTail m μ) :
    ∃ p : Circle→ℝ, Trig m p ∧ (∀ z,0≤p z) ∧ μ=spectral haarCircle p := by
  let p := rawReal m μ
  have hp : Continuous p := trig_cont (raw_trig m μ)
  let pp := fun z => max (p z) 0
  let pm := fun z => max (-p z) 0
  have hpp : Continuous pp := hp.max continuous_const
  have hpm : Continuous pm := hp.neg.max continuous_const
  have np (z) : 0≤pp z := le_max_right _ _
  have nm (z) : 0≤pm z := le_max_right _ _
  let νp := spectral haarCircle pp
  let νm := spectral haarCircle pm
  letI : IsFiniteMeasure νp := finite_cont_density hpp
  letI : IsFiniteMeasure νm := finite_cont_density hpm
  have he : μ+νm=νp := uq _ _ inferInstance inferInstance (all_moments_pos (fun h => by
    unfold momentZ at *
    rw [integral_add_measure (int_monomial μ _) (int_monomial νm _)]
    change momentZ μ (h:ℤ)+momentZ νm (h:ℤ)=momentZ νp (h:ℤ)
    unfold νm νp
    rw [density_moment haarCircle pp hpp.measurable np,
        density_moment haarCircle pm hpm.measurable nm,←raw_moment m μ h H]
    have i1 : Integrable (fun z : Circle => (p z:ℂ)*(z:ℂ)^(h:ℤ)) haarCircle :=
      ((Complex.continuous_ofReal.comp hp).mul (cont_monomial _))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have i2 : Integrable (fun z : Circle => (pm z:ℂ)*(z:ℂ)^(h:ℤ)) haarCircle :=
      ((Complex.continuous_ofReal.comp hpm).mul (cont_monomial _))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫ z, (p z:ℂ)*(z:ℂ)^(h:ℤ) ∂haarCircle) +
      (∫ z, (pm z:ℂ)*(z:ℂ)^(h:ℤ) ∂haarCircle)=_
    rw [←integral_add i1 i2]
    apply integral_congr_ae
    filter_upwards [] with z
    have e : p z+pm z=pp z := by
      unfold pp pm
      by_cases hz : 0≤p z
      · rw [max_eq_left hz,max_eq_right (by linarith)]; ring
      · rw [max_eq_right (le_of_not_ge hz),max_eq_left (by linarith)]; ring
    rw [←add_mul,←Complex.ofReal_add,e]))
  have hnon (z : Circle) : 0≤p z := by
    by_contra! hbad
    let U := {z : Circle | p z<0}
    have hU : IsOpen U := isOpen_lt hp continuous_const
    have hUm : MeasurableSet U := hU.measurableSet
    have hplus : νp U=0 := by
      unfold νp spectral
      rw [withDensity_apply _ hUm]
      apply lintegral_eq_zero_of_ae_eq_zero
      change ∀ᵐ a ∂(haarCircle.restrict U), ENNReal.ofReal (pp a)=0
      rw [ae_restrict_iff' hUm]
      filter_upwards [] with z hz
      have hz' : p z<0 := hz
      simp [pp,max_eq_right hz'.le]
    have hminus : 0<νm U := by
      unfold νm spectral
      rw [withDensity_apply _ hUm,setLIntegral_pos_iff hpm.measurable.ennreal_ofReal]
      have hh : Function.support (fun z => ENNReal.ofReal (pm z)) ∩ U=U := by
        ext u
        constructor
        · exact fun h => h.2
        · intro hu
          have hu' : p u<0 := hu
          refine ⟨?_,hu⟩
          rw [Function.mem_support, ENNReal.ofReal_ne_zero_iff]
          exact lt_of_lt_of_le (neg_pos.mpr hu') (le_max_left _ _)
      rw [hh]
      exact hU.measure_pos haarCircle ⟨z,hbad⟩
    have hEq := congrArg (fun η : Measure Circle => η U) he
    rw [Measure.add_apply,hplus] at hEq
    exact hminus.ne' (add_eq_zero.mp hEq).2
  have hm0 : νm=0 := by
    unfold νm spectral
    have hpm0 : (fun z => ENNReal.ofReal (pm z))=0 := by
      funext z
      simp [pm,max_eq_right (neg_nonpos.mpr (hnon z))]
    rw [hpm0,withDensity_zero]
  have hp' : pp=p := funext fun z => max_eq_left (hnon z)
  refine ⟨p,raw_trig m μ,hnon,?_⟩
  rw [hm0,add_zero] at he
  simpa [νp,hp'] using he

theorem tail_iff_degree (uq : FourierUnique) (m : ℕ) (μ : Measure Circle)
    [IsFiniteMeasure μ] : FourierTail m μ ↔
      ∃ p : Circle→ℝ, Trig m p ∧ (∀ z,0≤p z) ∧ μ=spectral haarCircle p := by
  refine ⟨signed_to_positive uq μ,?_⟩
  rintro ⟨p,hp,hn,rfl⟩ h hh
  exact trig_tail hp hn h hh

end
end Codiff
