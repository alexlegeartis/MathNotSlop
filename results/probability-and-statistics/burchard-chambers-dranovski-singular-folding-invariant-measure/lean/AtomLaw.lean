import Restrictions
import Atoms

noncomputable section
open Set Function Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Classical
namespace BCD

def k (x : C) : ℤ := if 0 < s 0 x then -1 else if s 0 x < 0 then 1 else 0

theorem R_singleton (b x : C) : R b ⁻¹' ({x}:Set C) = {R b x} := by
  ext y; simp only [mem_preimage,mem_singleton_iff]
  constructor <;> intro h
  · rw [← h,R_invol b]
  · rw [h,R_invol b]

theorem mass_map_R (b x : C) (μ : Measure C) :
    (μ.map (R b)).real {x} = μ.real {R b x} := by
  rw [map_measureReal_apply (R_meas b) (measurableSet_singleton x),R_singleton]

theorem mass_pos (b x : C) (p q : ℝ≥0) (μ : Measure C) [IsFiniteMeasure μ]
    (h : P b p q μ=μ) (hx : 0 < s b x) :
    μ.real {x} = (p:ℝ)*(μ.real {x}+μ.real {R b x}) := by
  have e := congrArg (fun m : Measure C => m.real {x}) (stationary_pos b p q μ h)
  have he : ({x}:Set C) ∩ Hpos b = {x} := inter_eq_left.mpr (singleton_subset_iff.mpr hx)
  letI := μ.isFiniteMeasure_map (R b)
  rw [measureReal_nnreal_smul_apply,measureReal_restrict_apply (measurableSet_singleton x),
    measureReal_restrict_apply (measurableSet_singleton x),he,
    measureReal_add_apply (measure_ne_top μ _) (measure_ne_top (μ.map _) _), mass_map_R] at e
  exact e

theorem mass_neg (b x : C) (p q : ℝ≥0) (μ : Measure C) [IsFiniteMeasure μ]
    (h : P b p q μ=μ) (hx : s b x < 0) :
    μ.real {x} = (q:ℝ)*(μ.real {x}+μ.real {R b x}) := by
  have e := congrArg (fun m : Measure C => m.real {x}) (stationary_neg b p q μ h)
  have he : ({x}:Set C) ∩ Hneg b = {x} := inter_eq_left.mpr (singleton_subset_iff.mpr hx)
  letI := μ.isFiniteMeasure_map (R b)
  rw [measureReal_nnreal_smul_apply,measureReal_restrict_apply (measurableSet_singleton x),
    measureReal_restrict_apply (measurableSet_singleton x),he,
    measureReal_add_apply (measure_ne_top μ _) (measure_ne_top (μ.map _) _), mass_map_R] at e
  exact e

theorem mass_balanced (b x : C) (μ : Measure C) [IsFiniteMeasure μ]
    (h : P b (1/2) (1/2) μ=μ) : μ.real {R b x}=μ.real {x} := by
  rw [← mass_map_R,balanced_reflect b μ h]

theorem mass_rotation (b : C) (p q : ℝ≥0) (hpq : p+q=1) (hp : 0<p) (hq : 0<q)
    (μ : Measure C) [IsFiniteMeasure μ] (h1 : P 0 p q μ=μ) (h2 : P b (1/2) (1/2) μ=μ) :
      ∀ x, μ.real {T b x} = ((p:ℝ)/(q:ℝ))^(k x) * μ.real {x} := by
  intro x
  have hc : (p:ℝ)+(q:ℝ)=1 := by exact_mod_cast hpq
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have e : T b x = R b (R 0 x) := congrFun (R_comp b).symm x
  rw [e,mass_balanced b (R 0 x) μ h2]
  have heq := congrArg (fun t : ℝ => t * μ.real {x}) hc
  rcases lt_trichotomy (s 0 x) 0 with hn|hz|hp0
  · have hh := mass_neg 0 x p q μ h1 hn
    simp only [k,if_neg (not_lt_of_ge hn.le),if_pos hn,zpow_one]
    rw [div_mul_eq_mul_div,eq_div_iff hq'.ne']
    nlinarith [heq]
  · simp [k,hz,s_zero_fixed hz]
  · have hh := mass_pos 0 x p q μ h1 hp0
    simp only [k,if_pos hp0,zpow_neg,zpow_one,inv_div]
    rw [div_mul_eq_mul_div,eq_div_iff hp'.ne']
    nlinarith [heq]

theorem orbit_injective (b : C) (hb : addOrderOf (b+b)=0) (x : C) :
    Injective (fun n : ℕ => (T b)^[n] x) := by
  have hiter (n : ℕ) : (T b)^[n] x = n • (b+b) + x := by exact add_left_iterate_apply _ _
  have aux (n m : ℕ) (hnm : n≤m) (h : n • (b+b) = m • (b+b)) : n=m := by
    by_contra hne
    have hs : (m-n) • (b+b) = 0 := by
      have e : n • (b+b) + (m-n) • (b+b) = n • (b+b) + 0 := by
        rw [← add_nsmul,Nat.add_sub_cancel' hnm,add_zero,h]
      exact add_left_cancel e
    exact (addOrderOf_eq_zero_iff'.mp hb (m-n) (by omega)) hs
  intro n m h
  have h' : n • (b+b) = m • (b+b) := add_right_cancel (by simpa only [hiter] using h)
  rcases le_total n m with hn|hm
  · exact aux n m hn h'
  · exact (aux m n hm h'.symm).symm

/-- Denjoy–Koksma on a circle with irrational translation, specialized to
    the two open semicircles' opposite integer signs and zero on the crease.
    Classical prior: Conze–Guivarc’h 2000, Lemma 5.1, equation (5.1.1), p.472. -/
def DK : Prop := ∀ b : C, addOrderOf (b+b)=0 → ∀ x : C, ∀ N : ℕ,
    ∃ n>N, |∑ j ∈ Finset.range n, k ((T b)^[j] x)| ≤ 4

theorem stationary_no_atoms (dk : DK) (b : C) (hb : addOrderOf (b+b)=0)
    (p q : ℝ≥0) (hpq : p+q=1) (hp : 0<p) (hq : 0<q)
    (μ : Measure C) [IsFiniteMeasure μ] (h1 : P 0 p q μ=μ) (h2 : P b (1/2) (1/2) μ=μ) :
    ∀ x, μ {x}=0 := by
  intro x
  have hc : 0<(p:ℝ)/(q:ℝ) := div_pos (by exact_mod_cast hp) (by exact_mod_cast hq)
  have e := FoldDK.no_atom μ (T b) k ((p:ℝ)/(q:ℝ)) hc (mass_rotation b p q hpq hp hq μ h1 h2)
    x (orbit_injective b hb x) (dk b hb x)
  exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp e
end BCD
