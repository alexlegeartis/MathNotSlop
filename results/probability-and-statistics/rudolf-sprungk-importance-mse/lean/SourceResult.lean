import Source
import Conditional
open Set Finset Filter MeasureTheory Topology
noncomputable section
namespace RS
variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
variable {μ : Measure Ω} {π : Measure S}
variable {F : Hist Ω} {X Y : ℕ→Ω→S} {P : S→Measure S} {weight : S×S→ℝ}

def centerObs (π : Measure S) (f : S→ℝ) : S→ℝ := fun y=>f y-ex π f
def rawEstimator (n : ℕ) (weight : S×S→ℝ) (X Y : ℕ→Ω→S) (f : S→ℝ) : RV Ω :=
  errRV n (weightRV weight X Y) (obsRV f Y) (fun w=>f (X 0 w))

theorem center_error (π : Measure S) (f : S→ℝ) (n : ℕ) :
    errRV n (weightRV weight X Y) (obsRV (centerObs π f) Y) (fun w=>centerObs π f (X 0 w)) =
      (fun w=>rawEstimator n weight X Y f w-ex π f) := by
  funext w
  unfold rawEstimator errRV estimate
  by_cases h : sumN n (fun i=>weightRV weight X Y i w)=0
  · simp [h,centerObs]
  · simp only [if_neg h,obsRV,centerObs,mul_sub]
    rw [sumN_sub]
    have H : sumN n (fun i=>weightRV weight X Y i w*ex π f)=
      sumN n (fun i=>weightRV weight X Y i w)*ex π f := by simp [sumN,sum_mul]
    rw [H]
    field_simp [h] <;> ring

/-- Literal stationary source model with normalized weights, centered error and fallback.
The scalar correction in the bound is stated in terms of the exact square-root variance. -/
theorem source_full [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    (M : MHData μ π F X Y P weight) {f : S→ℝ} (hf : Measurable f)
    (hfi : Integrable f π) {B : ℝ} (hB : 0≤B)
    (hb : ∀ y,|centerObs π f y|≤B)
    (hvar : Integrable (fun w=>(weight (X 0 w,Y 0 w)*centerObs π f (Y 0 w))^2) μ) :
    let a := ex π (fun y=>|centerObs π f y|)
    let v := ex μ (fun w=>(weight (X 0 w,Y 0 w)*centerObs π f (Y 0 w))^2)
    let err := fun n w=>rawEstimator n weight X Y f w-ex π f
    (0<a → ∀ n : ℕ,0<n → (n:ℝ)*sqMom μ (err n)≤B^2/a^2*(Real.sqrt v+Real.sqrt (v-a^2))^2 ∧
        (n:ℝ)*sqMom μ (err n)≤4*(B/a)^2*v) ∧
    (a=0 → ∀ n : ℕ,∀ᵐ w ∂μ,err n w=0) ∧
    Tendsto (fun n : ℕ=>(n:ℝ)*sqMom μ (err n)) atTop (𝓝 v) := by
  let k := centerObs π f
  have hm : Measurable k := hf.sub measurable_const
  have hz : ex π k=0 := by
    unfold k centerObs
    rw [ex_sub hfi (integrable_const _),ex_const,sub_self]
  let I := M.imp_of_centered hm hz hB hb
  have hSq : SqInt μ (Hseq (weightRV weight X Y) (obsRV k Y) 0) := ⟨I.mdsH.meas 0,hvar⟩
  have Herr (n : ℕ) := center_error (X:=X) (Y:=Y) (weight:=weight) π f n
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro ha n hn
    rw [←Herr n]
    exact ⟨I.finite_bound hSq ha hn,I.finite_bound_simple hSq ha hn⟩
  · intro ha n
    have E := I.zero_error ha n
    rw [Herr n] at E
    exact E
  · simp_rw [←Herr]
    exact I.limit (boundedCE μ) hSq
end RS
