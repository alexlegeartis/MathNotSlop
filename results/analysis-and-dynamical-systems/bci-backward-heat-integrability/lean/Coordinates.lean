import MassFactor
open scoped ENNReal NNReal Topology BigOperators
open MeasureTheory Filter Set
namespace BCI
noncomputable section
/-- Standard splitting of Cartesian Euclidean coordinates, with Lebesgue measure. -/
def split (d : ℕ) : (Fin (d+1)→ℝ) ≃ᵐ ℝ×(Fin d→ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0
theorem split_preserving (d : ℕ) : MeasurePreserving (split d) volume volume :=
  volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0
theorem split_apply (d : ℕ) (x : Fin (d+1)→ℝ) : split d x = (x 0, Fin.tail x) := by
  ext
  · simp [split]
  · simp [split,Fin.tail]
def splitL (d : ℕ) : (Fin (d+1)→ℝ) ≃L[ℝ] ℝ×(Fin d→ℝ) :=
  (Fin.consEquivL ℝ (fun _ : Fin (d+1)=>ℝ)).symm
theorem splitL_apply (d : ℕ) (x : Fin (d+1)→ℝ) : splitL d x = (x 0,Fin.tail x) := by
  rfl
theorem split_same (d : ℕ) : (split d : (Fin (d+1)→ℝ) → ℝ×(Fin d→ℝ)) = splitL d := by
  funext x; rw [split_apply,splitL_apply]
def heatFin (n : ℕ) (t : ℝ) (f : (Fin n→ℝ)→ℝ) (x : Fin n→ℝ) : ℝ :=
  ∫ y, (∏ i, kernel t (x i) (y i))*f y
theorem heatFin_normalized (n : ℕ) (t : ℝ) (f : (Fin n→ℝ)→ℝ) (x : Fin n→ℝ) :
    heatFin n t f x = ∫ y : Fin n→ℝ,
      ((Real.sqrt (4*Real.pi*t))⁻¹)^n * Real.exp (-(∑ i,(x i-y i)^2)/(4*t))*f y := by
  unfold heatFin kernel
  congr 1
  funext y
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.exp_sum]
  have heq : ∑ i : Fin n, -(x i-y i)^2/(4*t) = -(∑ i : Fin n,(x i-y i)^2)/(4*t) := by
    simp only [neg_div,Finset.sum_neg_distrib,Finset.sum_div]
  rw [heq]
theorem heatFin_split (d : ℕ) (t : ℝ) (f : ℝ×(Fin d→ℝ)→ℝ) :
    heatFin (d+1) t (f ∘ split d) = heatD d t f ∘ split d := by
  funext x
  unfold heatFin heatD
  let v : ℝ×(Fin d→ℝ)→ℝ := fun y =>
    kernel t (split d x).1 y.1 * (∏ i,kernel t ((split d x).2 i) (y.2 i))*f y
  have heq : (fun y : Fin (d+1)→ℝ => (∏ i, kernel t (x i) (y i))*(f ∘ split d) y) =
      fun y => v (split d y) := by
    funext y
    simp only [Fin.prod_univ_succ,Function.comp_apply,v,split_apply,Fin.tail]
  rw [heq,(split_preserving d).integral_comp' v]
  rfl
theorem memLp_split (d : ℕ) (p : ℝ≥0∞) (f : ℝ×(Fin d→ℝ)→ℝ) :
    MemLp (f ∘ split d) p volume ↔ MemLp f p volume := by
  have h := (split d).memLp_map_measure_iff (g:=f) (p:=p) (μ:=volume)
  rw [(split_preserving d).map_eq] at h
  exact h.symm
theorem smoothZero_split (d : ℕ) {f : ℝ×(Fin d→ℝ)→ℝ} (hf : SmoothZero f) :
    SmoothZero (f ∘ split d) := by
  rw [split_same]
  exact smoothZero_equiv (splitL d) hf
theorem heatFin_Lp_iff (gauss : GaussianCosIntegral) (d : ℕ) (β b : ℝ)
    {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    MemLp (heatFin (d+1) t (extend d (g β b) ∘ split d)) (ENNReal.ofReal p) volume ↔
      LP p (heat t (g β b)) := by
  rw [heatFin_split, memLp_split]
  exact heatD_Lp_iff gauss d β b hp ht
end
end BCI
