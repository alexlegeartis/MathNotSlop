import Positive
import Bridge
noncomputable section
open Real Set Filter Topology MeasureTheory Finset
namespace StudentMix

-- The original one-dimensional BV Conjecture 3 explicitly restricts
-- mixing orders to [ν,∞); d=0 in our predecessor convention.
def OriginalMixture (ν c:ℝ):Prop :=
  ∃ μ:Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ s ∂μ,ν≤s) ∧ DensityEquation 0 ν c μ

theorem original_classification (h:LargePrior) (P:PowerExpansionPrior) (F:FourierPrior)
    (T:TailPrior) (S:SmallPrior) (B:DiscretePrior) (Bplus:PositivePrior)
    {ν c:ℝ} (hν:0<ν) (hc:0<c):
    OriginalMixture ν c ↔ Allowed ν c:=by
  constructor
  · intro H
    obtain ⟨μ,hprob,hp,hm⟩:=H
    letI:=hprob
    have Hpos:∀ᵐ s ∂μ,0<s:=hp.mono (fun _ hs=>hν.trans_le hs)
    exact (necessary_classification h P F T S B 0 hν hc μ Hpos hm).1
  · intro Ha
    obtain ⟨μ,hprob,hp,hm⟩:=sufficient_classification F Bplus 0 hν hc Ha
    letI:=hprob
    obtain ⟨_,J,_,_,_,hs⟩:=necessary_classification h P F T S B 0 hν hc μ hp hm
    refine ⟨μ,hprob,?_ ,hm⟩
    filter_upwards [hs] with x hx
    obtain ⟨j,hj,rfl⟩:=hx
    linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem original_conjecture_false (h:LargePrior) (P:PowerExpansionPrior) (F:FourierPrior)
    (T:TailPrior) (S:SmallPrior) (B:DiscretePrior) (Bplus:PositivePrior):
    ¬ OriginalMixture 1 (3/2) := by
  rw [original_classification h P F T S B Bplus (by norm_num) (by norm_num)]
  intro ha
  rcases ha with h|h|⟨m,N,hm,hN,he,_⟩
  · norm_num at h
  · norm_num at h
  · have H:(1:ℝ)≤m:=by exact_mod_cast (show 1≤m by omega)
    linarith

theorem singleton_full_mass (μ:Measure ℝ) [IsProbabilityMeasure μ] {ν:ℝ}
    (h:∀ᵐ x ∂μ,∃ j:ℕ,j≤0∧x=ν+j):μ.real {ν}=1:=by
  have hh:∀ᵐ x ∂μ,x∈({ν}:Set ℝ):=by
    filter_upwards [h] with x hx
    obtain ⟨j,hj,hxj⟩:=hx
    have hj0:j=0:=by omega
    simpa [hj0] using hxj
  have he:μ {ν}=μ univ:=(ae_mem_iff_measure_eq (measurableSet_singleton ν).nullMeasurableSet).mp hh
  rw [measureReal_def,he,measure_univ]
  simp

theorem all_mixtures_endpoint_scope (h:LargePrior) (P:PowerExpansionPrior) (F:FourierPrior)
    (T:TailPrior) (S:SmallPrior) (B:DiscretePrior) (d:ℕ) {ν c:ℝ}
    (hν:0<ν) (hc:0<c) (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (hp:∀ᵐ x ∂μ,0<x) (H:DensityEquation d ν c μ):
    ∃ J:ℕ,Mlevel ν c=ν+J ∧ 0<μ.real {ν}∧0<μ.real {Mlevel ν c}∧
      (∀ᵐ x ∂μ,∃ j:ℕ,j≤J∧x=ν+j)∧(J=0→μ.real {ν}=1):=by
  obtain ⟨_,J,hM,hmin,hmax,hs⟩:=necessary_classification h P F T S B d hν hc μ hp H
  refine ⟨J,hM,hmin,hmax,hs,?_⟩
  intro hj
  subst J
  exact singleton_full_mass μ hs

end StudentMix
