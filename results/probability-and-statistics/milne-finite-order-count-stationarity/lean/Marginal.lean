import Core
import Mathlib.MeasureTheory.Measure.Haar.Unique

namespace MFC
open scoped BigOperators ENNReal Matrix
open MeasureTheory Set Matrix
noncomputable section

lemma base_positive_mass (k:ℕ) : intensity (@base k) univ≠0 := by
  let B:Set (Fin k→ℝ):=univ.pi (fun _=>J 0)
  have hB:MeasurableSet B:=MeasurableSet.pi countable_univ (fun _ _=>J_meas 0)
  have hbase:∀ x∈B,base x=1:=by
    intro x hx
    have H:∀ j,x j∈box k:=fun j=>J_subset_box (Nat.zero_le k) (hx j (mem_univ j))
    exact Set.indicator_of_mem (box_spread x H) _
  have E:intensity (@base k) B=1:=by
    rw [intensity,withDensity_apply _ hB]
    have H:(∫⁻ x in B,ENNReal.ofReal (base x))=∫⁻ _ in B,(1:ℝ≥0∞):=
      setLIntegral_congr_fun hB (fun x hx=>by simp [hbase x hx])
    rw [H,lintegral_const, Measure.restrict_apply_univ,one_mul]
    unfold B
    rw [volume_pi_pi]
    simp [J_volume]
  intro Z
  have H:=measure_mono (μ:=intensity (@base k)) (Set.subset_univ B)
  rw [E,Z] at H
  exact one_ne_zero (le_antisymm H zero_le)

lemma intensity_shift {k:ℕ} (d:(Fin k→ℝ)→ℝ) (hd:∀ x t,d (shift t x)=d x)
    (t:ℝ) : Measure.map (shift t) (intensity d)=intensity d := by
  have hm:Measurable (shift (k:=k) t):=by unfold shift; fun_prop
  ext s hs
  rw [Measure.map_apply hm hs,intensity, withDensity_apply _ (hm hs),withDensity_apply _ hs]
  rw [← lintegral_indicator (hm hs),← lintegral_indicator hs]
  let f:(Fin k→ℝ)→ℝ≥0∞:=s.indicator (fun x=>ENNReal.ofReal (d x))
  have E: (shift t ⁻¹' s).indicator (fun x=>ENNReal.ofReal (d x)) =
      fun x=>f (x + (fun _:Fin k=>t)):=by
    funext x
    have H:x+(fun _:Fin k=>t)=shift t x:=rfl
    rw [H]
    by_cases Hs:shift t x∈s
    · simp [f,Set.indicator_of_mem Hs,Set.indicator_of_mem (show x∈shift t⁻¹' s from Hs),hd]
    · have Hsx:x∉shift t⁻¹' s:=Hs
      simp [f,Set.indicator_of_notMem Hs,Set.indicator_of_notMem Hsx]
  rw [E]
  exact lintegral_add_right_eq_self (fun _:Fin k=>t) (f:=f)

lemma proj_finite {k:ℕ} {d:(Fin k→ℝ)→ℝ} (hd:Controlled d) (i:Fin k)
    {A:Set ℝ} (hA:MeasurableSet A) {R:ℝ} (hR:0≤R) (hAR:A⊆Icc (-R) R) :
    Measure.map (fun x:Fin k→ℝ=>x i) (intensity d) A≠∞ := by
  have hm:Measurable (fun x:Fin k→ℝ=>x i):=measurable_pi_apply i
  rw [Measure.map_apply hm hA]
  have hB:BoundedSets (fun _:Fin 1=>A):=⟨R,hR,fun _=>hAR⟩
  have HT:=finite_touch (k:=k) hd (A:=fun _:Fin 1=>A) (fun _=>hA) hB
  apply ne_top_of_le_ne_top HT
  apply measure_mono
  intro x hx
  exact ⟨i,0,hx⟩

lemma haar_projection_verified : HaarProjectionInput := by
  intro k d hd htouch Hinv Hnonzero i
  let μ:Measure ℝ:=Measure.map (fun x:Fin k→ℝ=>x i) (intensity d)
  have hm:Measurable (fun x:Fin k→ℝ=>x i):=measurable_pi_apply i
  have hu:μ univ≠0:=by
    simp [μ,Measure.map_apply hm MeasurableSet.univ,Hnonzero]
  letI : IsFiniteMeasureOnCompacts μ := ⟨by
    intro K hK
    obtain ⟨a,ha⟩:=hK.bddBelow
    obtain ⟨b,hb⟩:=hK.bddAbove
    let R:=max |a| |b|
    have hR:0≤R:=le_trans (abs_nonneg a) (le_max_left _ _)
    have hKR:K⊆Icc (-R) R:=by
      intro x hx
      have A:=ha hx
      have B:=hb hx
      refine ⟨?_,?_⟩
      · have LA:|a|≤R:=le_max_left _ _
        linarith [neg_abs_le a]
      · have LB:|b|≤R:=le_max_right _ _
        linarith [le_abs_self b]
    exact lt_top_iff_ne_top.mpr (proj_finite hd i hK.measurableSet hR hKR)⟩
  letI : μ.IsAddLeftInvariant := ⟨by
    intro t
    unfold μ
    have hs:Measurable (shift (k:=k) t):=by unfold shift;fun_prop
    rw [Measure.map_map (by fun_prop : Measurable (fun x:ℝ=>t+x)) hm]
    have E:(fun x:Fin k→ℝ=>t+x i)=(fun x=>x i) ∘ shift t:=by
      funext x; simp [shift,add_comm]
    change Measure.map (fun x:Fin k→ℝ=>t+x i) (intensity d)=_
    rw [E,← Measure.map_map hm hs,intensity_shift d Hinv t]⟩
  have H:=Measure.isAddLeftInvariant_eq_smul μ (volume:Measure ℝ)
  let c:NNReal:=Measure.addHaarScalarFactor μ (volume:Measure ℝ)
  have H' : μ=c • volume:=H
  have hc:c≠0:=by
    intro Z
    have H0:μ=0:=H'.trans (by rw [Z,zero_smul])
    exact hu (by rw [H0];simp)
  exact ⟨(c:ℝ≥0∞),by exact_mod_cast hc,ENNReal.coe_ne_top,by exact H'⟩

/-- Each Poisson marginal is characterized by its empty-set probability
    at every bounded measurable test; hence equal one-set counts suffice
    to transfer the exact reference rates. -/
lemma marginal_match {m p:ℕ} {P Q:Process m} (hp:0<p) (Eq:EqualOrder p P Q)
    (j:Fin m) (μ ν:Measure ℝ)
    (HP:MarginalPoisson P j μ) (HQ:MarginalPoisson Q j ν) :
    MarginalPoisson P j ν := by
  have means:∀ A:Set ℝ,MeasurableSet A→BoundedSets (fun _:Fin 1=>A)→μ.real A=ν.real A:=by
    intro A hA hb
    let B:Fin 1→Set ℝ:=fun _=>A
    have Hpair:Pairwise (fun i j=>Disjoint (B i) (B j)):=by
      intro a b hab
      exact False.elim (hab (Subsingleton.elim _ _))
    have Ep:=HP 1 B (fun _=>hA) hb Hpair (fun _=>0)
    have Eq' :=HQ 1 B (fun _=>hA) hb Hpair (fun _=>0)
    have H:=one_event_of_order hp Eq j A hA 0
    have EP:P {N|N j A=0}=ENNReal.ofReal (Real.exp (-μ.real A)):=by
      simpa [B,poissonMass,Fintype.prod_unique] using Ep
    have EQ:Q {N|N j A=0}=ENNReal.ofReal (Real.exp (-ν.real A)):=by
      simpa [B,poissonMass,Fintype.prod_unique] using Eq'
    rw [EP,EQ] at H
    have Z:=congrArg ENNReal.toReal H
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,ENNReal.toReal_ofReal (Real.exp_pos _).le] at Z
    have E:=Real.exp_injective Z
    linarith
  intro q A hA hb hdisj n
  rw [HP q A hA hb hdisj n]
  apply Finset.prod_congr rfl
  intro r _
  have Br:BoundedSets (fun _:Fin 1=>A r):=by
    obtain ⟨R,hR,hAR⟩:=hb
    exact ⟨R,hR,fun _=>hAR r⟩
  rw [means (A r) (hA r) Br]

theorem marked_homogeneous (p:ℕ) (hp:0<p)
    {P Q:Process (2^p)} (HP:ClusterResult pert id (fun _=>1) P)
    (HQ:ClusterResult base id (fun _=>1) Q) (E:EqualOrder p P Q) :
    HomogeneousMarginals P ∧ HomogeneousMarginals Q := by
  have H:=haar_projection_verified (2^p) base (base_controlled _)
    (fun _ _ hA hb=>finite_touch (base_controlled _) hA hb) base_shift (base_positive_mass _)
  constructor
  · intro j
    obtain ⟨c,hc0,hcInf,hEq⟩:=H j
    refine ⟨c,hc0,hcInf,?_⟩
    rw [← hEq]
    exact marginal_match hp E j _ _
      (HP.marginal j j rfl (fun l h=>h) rfl)
      (HQ.marginal j j rfl (fun l h=>h) rfl)
  · intro j
    obtain ⟨c,hc0,hcInf,hEq⟩:=H j
    refine ⟨c,hc0,hcInf,?_⟩
    rw [← hEq]
    exact HQ.marginal j j rfl (fun l h=>h) rfl

end
end MFC

