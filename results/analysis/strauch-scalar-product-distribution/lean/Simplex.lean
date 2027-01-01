import Distribution
import Choose
import Inclusion
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Strauch
noncomputable section

def simpDomain (s : ℕ) (x : ℝ) : Set (Fin s → ℝ) :=
  {z | (∀ i, 0 < z i) ∧ total s z < x}
def viol {s : ℕ} (J : Finset (Fin s)) : Set (Fin s → ℝ) := {z | ∀ i ∈ J, 1 < z i}
def cubeCut (s : ℕ) (x : ℝ) : Set (Fin s → ℝ) :=
  {z | (∀ i, z i ∈ Ioc 0 1) ∧ total s z < x}
def poly {s : ℕ} (k : Fin s → ℕ) (z : Fin s → ℝ) : ℝ := ∏ i, (1-z i)^k i

theorem poly_cont {s : ℕ} (k : Fin s → ℕ) : Continuous (poly k) := by
  unfold poly; fun_prop

theorem simpDomain_meas (s : ℕ) (x : ℝ) : MeasurableSet (simpDomain s x) := by
  have heq : simpDomain s x = (⋂ i : Fin s, {z : Fin s → ℝ | 0 < z i}) ∩ {z | total s z < x} := by
    ext z; simp [simpDomain]
  rw [heq]
  exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)).inter
    (measurableSet_lt (total_cont s).measurable measurable_const)

theorem viol_meas {s : ℕ} (J : Finset (Fin s)) : MeasurableSet (viol J) := by
  have heq : viol J = ⋂ i : Fin s, ⋂ _ : i ∈ J, {z : Fin s → ℝ | 1 < z i} := by
    ext z; simp [viol]
  rw [heq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const (measurable_pi_apply i)

theorem cubeCut_meas (s : ℕ) (x : ℝ) : MeasurableSet (cubeCut s x) := by
  have heq : cubeCut s x = (⋂ i : Fin s, (fun z : Fin s→ℝ => z i) ⁻¹' Ioc 0 1) ∩
      {z | total s z < x} := by ext z; simp [cubeCut]
  rw [heq]
  exact (MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioc).inter
    (measurableSet_lt (total_cont s).measurable measurable_const)

theorem cubeCut_sub (s : ℕ) (x : ℝ) : cubeCut s x ⊆ simpDomain s x := by
  intro z hz
  exact ⟨fun i => (hz.1 i).1,hz.2⟩

theorem simpDomain_bdd (s : ℕ) (x : ℝ) :
    simpDomain s x ⊆ Icc (fun _ : Fin s => (0:ℝ)) (fun _ => max x 0) := by
  intro z hz
  refine ⟨fun i => (hz.1 i).le,fun i => ?_⟩
  have hh : z i ≤ total s z := Finset.single_le_sum (f:=z)
    (fun j _ => (hz.1 j).le) (Finset.mem_univ i)
  exact hh.trans (hz.2.le.trans (le_max_left _ _))

theorem integrable_simp_of_cont {s : ℕ} (f : (Fin s→ℝ) → ℝ) (hf : Continuous f) (x : ℝ) :
    IntegrableOn f (simpDomain s x) volume :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set (simpDomain_bdd s x)

theorem prod_one_sub_ind {s : ℕ} (z : Fin s→ℝ) :
    (∏ i, (1 - if 1 < z i then (1:ℝ) else 0)) = (if ∀ i, z i ≤ 1 then 1 else 0) := by
  by_cases h : ∀ i, z i ≤ 1
  · rw [if_pos h]
    exact Finset.prod_eq_one fun i _ => by simp [not_lt.mpr (h i)]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    rw [if_neg (by intro h; exact (not_le.mpr hi) (h i))]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem indicator_ie {s : ℕ} (k : Fin s→ℕ) (x : ℝ) :
    (cubeCut s x).indicator (poly k) =
      fun z => ∑ J ∈ (Finset.univ : Finset (Fin s)).powerset,
        (-1:ℝ)^J.card * ((simpDomain s x ∩ viol J).indicator (poly k)) z := by
  ext z
  by_cases h : z ∈ simpDomain s x
  · have hc : z ∈ cubeCut s x ↔ ∀ i, z i ≤ 1 := by
      exact ⟨fun hz i => (hz.1 i).2,fun hz => ⟨fun i => ⟨h.1 i,hz i⟩,h.2⟩⟩
    have hh : (cubeCut s x).indicator (poly k) z =
        (if ∀ i, z i ≤ 1 then 1 else 0) * poly k z := by
      by_cases hc' : ∀ i, z i ≤ 1 <;> simp [hc,hc']
    rw [hh,← prod_one_sub_ind z,ie_cube z,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro J _
    by_cases hj : ∀ i ∈ J, 1 < z i
    · simp [hj,h,viol,Set.indicator]
    · simp [hj,h,viol,Set.indicator]
  · have hc : z ∉ cubeCut s x := fun hz => h (cubeCut_sub s x hz)
    simp [hc,h]

def shift {s : ℕ} (J : Finset (Fin s)) : Fin s→ℝ := fun i => if i ∈ J then 1 else 0

theorem shifted_domain {s : ℕ} (J : Finset (Fin s)) (x : ℝ) (z : Fin s→ℝ) :
    z + shift J ∈ simpDomain s x ∩ viol J ↔ z ∈ simpDomain s (x-J.card) := by
  have hsum : total s (z+shift J) < x ↔ total s z < x-J.card := shift_coords J z x
  constructor
  · intro h
    refine ⟨fun i => ?_, hsum.mp h.1.2⟩
    by_cases hi : i ∈ J
    · have h' := h.2 i hi
      change 1 < z i + (if i ∈ J then 1 else 0) at h'
      simp [hi] at h'; linarith
    · have h' := h.1.1 i
      simpa [shift,hi] using h'
  · intro h
    refine ⟨⟨fun i => ?_,hsum.mpr h.2⟩,fun i hi => ?_⟩
    · change 0 < z i + (if i ∈ J then 1 else 0)
      split_ifs <;> linarith [h.1 i]
    · change 1 < z i + (if i ∈ J then 1 else 0)
      simp [hi,h.1 i]

theorem shift_integral {s : ℕ} (J : Finset (Fin s)) (x : ℝ) (f : (Fin s→ℝ) → ℝ) :
    (∫ z in simpDomain s x ∩ viol J, f z) =
      ∫ z in simpDomain s (x-J.card), f (z+shift J) := by
  rw [← integral_indicator ((simpDomain_meas s x).inter (viol_meas J)),
    ← integral_add_right_eq_self ((simpDomain s x ∩ viol J).indicator f) (shift J),
    ← integral_indicator (simpDomain_meas s _)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : z ∈ simpDomain s (x-J.card)
  · rw [indicator_of_mem ((shifted_domain J x z).2 h),indicator_of_mem h]
  · rw [indicator_of_notMem (fun hz => h ((shifted_domain J x z).1 hz)),indicator_of_notMem h]

end
end Strauch
