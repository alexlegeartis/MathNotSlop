import ExpJet
import Linear
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace FromHH
open MeasureTheory Set Filter Finset Topology

/-- Actual positive measure supported on the closed interval [0,L]. -/
def Supported (ν : Measure ℝ) (L : ℝ) : Prop := ∀ᵐ l ∂ν, l∈Icc 0 L
noncomputable def mixJet (ν : Measure ℝ) : Jet := fun j x ↦ ∫ l,expJet l j x ∂ν

theorem expJet_meas (ν : Measure ℝ) (j : ℕ) (x : ℝ) : AEStronglyMeasurable (fun l ↦ expJet l j x) ν := by
  apply Continuous.aestronglyMeasurable
  unfold expJet; fun_prop

theorem expJet_bound {l L x c : ℝ} (hl : 0≤l) (hlL : l≤L) (hc : 0≤c) (hxc : x≤c) (j : ℕ) :
    ‖expJet l j x‖≤L^j*Real.exp (L*c) := by
  unfold expJet
  rw [Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul (pow_le_pow_left₀ hl hlL _) (Real.exp_le_exp.mpr _) (Real.exp_pos _).le (pow_nonneg (hl.trans hlL) _)
  exact (mul_le_mul_of_nonneg_left hxc hl).trans (mul_le_mul_of_nonneg_right hlL hc)

theorem expJet_integrable (ν : Measure ℝ) [IsFiniteMeasure ν] {L : ℝ} (hL : 0≤L)
    (hs : Supported ν L) (j : ℕ) (x : ℝ) : Integrable (fun l ↦ expJet l j x) ν := by
  apply (integrable_const (L^j*Real.exp (L*max x 0))).mono' (expJet_meas ν j x)
  filter_upwards [hs] with l hl
  exact expJet_bound hl.1 hl.2 (le_max_right _ _) (le_max_left _ _) j

theorem mix_deriv (ν : Measure ℝ) [IsFiniteMeasure ν] {L : ℝ} (hL : 0≤L)
    (hs : Supported ν L) (j : ℕ) (x : ℝ) : HasDerivAt (mixJet ν j) (mixJet ν (j+1) x) x := by
  let C := L^(j+1)*Real.exp (L*max (x+1) 0)
  have hS : Iio (x+1)∈𝓝 x := Iio_mem_nhds (by linarith)
  have hbd : ∀ᵐ l ∂ν, ∀ t∈Iio (x+1), ‖expJet l (j+1) t‖≤C := by
    filter_upwards [hs] with l hl t ht
    exact expJet_bound hl.1 hl.2 (le_max_right _ _) (ht.le.trans (le_max_left _ _)) (j+1)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=ν) (F:=fun t l ↦ expJet l j t) (F':=fun t l ↦ expJet l (j+1) t)
    (bound:=fun _ ↦ C) hS (Eventually.of_forall (fun t ↦ expJet_meas ν j t))
    (expJet_integrable ν hL hs j x) (expJet_meas ν (j+1) x) hbd (integrable_const C)
    (Eventually.of_forall (fun l t _ ↦ expJet_deriv l j t))
  exact h.2

theorem mix_smooth (ν : Measure ℝ) [IsFiniteMeasure ν] {L : ℝ} (hL : 0≤L)
    (hs : Supported ν L) : Smooth (mixJet ν) :=
  fun j x _ ↦ (mix_deriv ν hL hs j x).hasDerivWithinAt

section Transfer
variable {α : Type*} [MeasurableSpace α] (ν : Measure α) (v : α→Jet)
variable (h : ∀ j x, Integrable (fun z ↦ v z j x) ν)

noncomputable def integrateJet : Jet := fun j x ↦ ∫ z,v z j x ∂ν

include h

theorem integrable_L (k : ℕ) : Integrable (fun z ↦ L (v z) k) ν := by
  unfold L
  exact ((h 0 _).add (integrable_finsetSum (Ico 1 k) (fun j _ ↦ (h (2*j) _).const_mul (d j)))).add
    ((h (2*k) 0).const_mul (d k))

theorem integrable_U (k : ℕ) : Integrable (fun z ↦ U (v z) k) ν := by
  unfold U
  exact ((h 0 _).add (integrable_finsetSum (Ico 1 k) (fun j _ ↦ (h (2*j) _).const_mul (d j)))).add
    (((h (2*k-1) 1).sub (h (2*k-1) (b k))).const_mul (d k/a k))

theorem integral_L (k : ℕ) : L (integrateJet ν v) k=∫ z,L (v z) k ∂ν := by
  unfold L integrateJet
  let A : α→ℝ := fun z ↦ v z 0 (1/2)
  let B : α→ℝ := fun z ↦ ∑ j∈Ico 1 k,d j*v z (2*j) (mu (j+1))
  let C : α→ℝ := fun z ↦ d k*v z (2*k) 0
  have hA : Integrable A ν := h 0 _
  have hB : Integrable B ν := integrable_finsetSum _ (fun j _ ↦ (h (2*j) _).const_mul (d j))
  have hC : Integrable C ν := (h (2*k) 0).const_mul (d k)
  change (∫ z,A z ∂ν)+(∑ j∈Ico 1 k,d j*(∫ z,v z (2*j) (mu (j+1)) ∂ν))+
    d k*(∫ z,v z (2*k) 0 ∂ν)=∫ z,A z+B z+C z ∂ν
  have Hsum : (∫ z,A z+B z+C z ∂ν)=(∫ z,A z ∂ν)+(∫ z,B z ∂ν)+(∫ z,C z ∂ν) := by
    calc
      _ = (∫ z,A z+B z ∂ν)+(∫ z,C z ∂ν) := integral_add (hA.add hB) hC
      _ = _ := by rw [show (∫ z,A z+B z ∂ν)=(∫ z,A z ∂ν)+(∫ z,B z ∂ν) from integral_add hA hB]
  rw [Hsum]
  have HB : (∫ z,B z ∂ν)=∑ j∈Ico 1 k, (∫ z,d j*v z (2*j) (mu (j+1)) ∂ν) :=
    integral_finsetSum (Ico 1 k) (fun j _ ↦ (h (2*j) (mu (j+1))).const_mul (d j))
  rw [HB]
  unfold C
  simp only [integral_const_mul]

theorem integral_U (k : ℕ) : U (integrateJet ν v) k=∫ z,U (v z) k ∂ν := by
  unfold U integrateJet
  let A : α→ℝ := fun z ↦ v z 0 (1/2)
  let B : α→ℝ := fun z ↦ ∑ j∈Ico 1 k,d j*v z (2*j) (b (j+1))
  let C : α→ℝ := fun z ↦ d k/a k*(v z (2*k-1) 1-v z (2*k-1) (b k))
  have hA : Integrable A ν := h 0 _
  have hB : Integrable B ν := integrable_finsetSum _ (fun j _ ↦ (h (2*j) _).const_mul (d j))
  have hC : Integrable C ν := ((h (2*k-1) 1).sub (h (2*k-1) (b k))).const_mul _
  change (∫ z,A z ∂ν)+(∑ j∈Ico 1 k,d j*(∫ z,v z (2*j) (b (j+1)) ∂ν))+
    d k/a k*((∫ z,v z (2*k-1) 1 ∂ν)-(∫ z,v z (2*k-1) (b k) ∂ν))=∫ z,A z+B z+C z ∂ν
  have Hsum : (∫ z,A z+B z+C z ∂ν)=(∫ z,A z ∂ν)+(∫ z,B z ∂ν)+(∫ z,C z ∂ν) := by
    calc
      _ = (∫ z,A z+B z ∂ν)+(∫ z,C z ∂ν) := integral_add (hA.add hB) hC
      _ = _ := by rw [show (∫ z,A z+B z ∂ν)=(∫ z,A z ∂ν)+(∫ z,B z ∂ν) from integral_add hA hB]
  rw [Hsum]
  have HB : (∫ z,B z ∂ν)=∑ j∈Ico 1 k, (∫ z,d j*v z (2*j) (b (j+1)) ∂ν) :=
    integral_finsetSum (Ico 1 k) (fun j _ ↦ (h (2*j) (b (j+1))).const_mul (d j))
  rw [HB]
  unfold C
  simp only [integral_const_mul,integral_sub (h (2*k-1) 1) (h (2*k-1) (b k))]

theorem integrated_nested (hn : ∀ᵐ z ∂ν, Nested (v z)) : Nested (integrateJet ν v) := by
  intro k hk
  rw [integral_L ν v h,integral_L ν v h,integral_U ν v h,integral_U ν v h]
  exact ⟨integral_mono_ae (integrable_L ν v h k) (integrable_L ν v h (k+1))
      (hn.mono fun z hz ↦ (hz k hk).1),
    integral_mono_ae (integrable_U ν v h (k+1)) (integrable_U ν v h k)
      (hn.mono fun z hz ↦ (hz k hk).2)⟩
end Transfer

theorem mixture_nested (ν : Measure ℝ) [IsFiniteMeasure ν] {L : ℝ} (h : Cutoff L)
    (hs : Supported ν L) (A B C : ℝ) :
    Smooth (addJet (polyJet A B C) (mixJet ν)) ∧ Nested (addJet (polyJet A B C) (mixJet ν)) := by
  have hN : Nested (mixJet ν) := by
    apply integrated_nested ν expJet (expJet_integrable ν h.1.le hs)
    filter_upwards [hs] with l hl
    exact (exp_range h hl.1).2 hl.2
  exact ⟨smooth_add _ _ (poly_smooth A B C) (mix_smooth ν h.1.le hs),
    nested_add _ _ (poly_nested A B C) hN⟩

end FromHH
