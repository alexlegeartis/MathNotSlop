import Hawkins.Sequences
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology
namespace Hawkins

open Real (log)
open Asymptotics

lemma derivative_top (P : Polynomial ℝ) (hd : 2 ≤ P.natDegree) (ha : 0 < P.leadingCoeff) :
    Tendsto (fun x => P.derivative.eval x) atTop atTop := by
  have hc : 0 < P.derivative.coeff (P.natDegree-1) := by
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ P.natDegree)]
    exact mul_pos ha (by positivity)
  have he := le_antisymm (Polynomial.natDegree_derivative_le P)
    (Polynomial.le_natDegree_of_ne_zero hc.ne')
  apply P.derivative.tendsto_atTop_of_leadingCoeff_nonneg
  · rw [← Polynomial.natDegree_pos_iff_degree_pos, he]
    omega
  · rw [Polynomial.leadingCoeff, he]
    exact hc.le

lemma integer_tail {u : ℕ → ℤ} {f : ℕ → ℝ} (hu : ∀ n, (u n : ℝ) = f n)
    (hf : Tendsto f atTop atTop) (hg : ∀ᶠ n in atTop, f n < f (n+1)) :
    Growing (fun n => (u n).toNat) ∧ (fun n => ((u n).toNat : ℝ)) =ᶠ[atTop] f := by
  have hl : ∀ᶠ n in atTop, 3 ≤ u n := by
    filter_upwards [hf.eventually_ge_atTop 3] with i hi
    rw [← hu] at hi
    exact_mod_cast hi
  constructor
  · filter_upwards [hl, hg] with i hi hg'
    rw [← hu, ← hu] at hg'
    have hi' : u i < u (i+1) := by exact_mod_cast hg'
    omega
  · filter_upwards [hl] with i hi
    rw [← hu, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]

/-- Polynomial arguments are 1,...,n. Negative values become zero and never count. -/
def polynomial (P : Polynomial ℤ) (i : ℕ) : ℕ := (P.eval ((i:ℤ)+1)).toNat

lemma polynomial_growth' {u : ℕ → ℤ} (P : Polynomial ℝ) (hd : 2 ≤ P.natDegree)
    (ha : 0 < P.leadingCoeff) (hu : ∀ i, (u i : ℝ) = P.eval ((i+1 : ℕ):ℝ)) :
    Growing (fun n => (u n).toNat) ∧
    Tendsto (fun n => ((u n).toNat : ℝ) ^ (1/(P.natDegree : ℝ)) / n)
      atTop (𝓝 (P.leadingCoeff ^ (1/(P.natDegree : ℝ)))) := by
  have hn : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hp := (P.tendsto_atTop_of_leadingCoeff_nonneg
    (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)) ha.le).comp hn
  obtain ⟨B,hB⟩ := eventually_atTop.mp ((derivative_top P hd ha).eventually_gt_atTop 0)
  have hmono : StrictMonoOn (fun x => P.eval x) (Set.Ici B) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun x _ => (P.hasDerivAt x).continuousAt.continuousWithinAt
    · intro x hx
      rw [(P.hasDerivAt x).deriv]
      exact hB x (interior_subset hx)
  have hinc : ∀ᶠ n : ℕ in atTop, P.eval ((n+1 : ℕ):ℝ) < P.eval ((n+1+1 : ℕ):ℝ) := by
    filter_upwards [hn.eventually_ge_atTop B] with i hi
    have hlt : ((i+1 : ℕ):ℝ) < (i+1+1 : ℕ) := by exact_mod_cast Nat.lt_succ_self (i+1)
    exact hmono hi (le_trans hi hlt.le) hlt
  obtain ⟨hg,he⟩ := integer_tail hu hp hinc
  refine ⟨hg, ?_⟩
  let d : ℝ := P.natDegree
  have hd' : 0 < d := Nat.cast_pos.mpr (by omega)
  have hz : ∀ᶠ n : ℕ in atTop, P.leadingCoeff * ((n+1:ℕ):ℝ)^P.natDegree ≠ 0 :=
    Eventually.of_forall fun n => by positivity
  have hr := (isEquivalent_iff_tendsto_one hz).mp (P.isEquivalent_atTop_lead.comp_tendsto hn)
  have ht : Tendsto (fun n : ℕ => ((u n).toNat : ℝ) / ((n+1 : ℕ):ℝ)^P.natDegree)
      atTop (𝓝 P.leadingCoeff) := by
    have H := hr.mul_const P.leadingCoeff
    rw [one_mul] at H
    refine H.congr' ?_
    filter_upwards [he] with i hi
    simp only [Pi.div_apply, Function.comp_apply]
    rw [hi]
    field_simp
  have H := (ht.rpow_const (p := 1/d) (Or.inl ha.ne')).mul (shift_ratio 1)
  rw [mul_one] at H
  refine H.congr fun i => ?_
  have hi : (0:ℝ) < ((i+1:ℕ):ℝ) := by positivity
  have he' : (((i+1:ℕ):ℝ)^P.natDegree) ^ (1/d) = ((i+1:ℕ):ℝ) := by
    rw [← Real.rpow_natCast_mul hi.le, show (P.natDegree : ℝ) * (1/d) = 1 from
      mul_one_div_cancel hd'.ne', Real.rpow_one]
  rw [Real.div_rpow (by positivity) (by positivity), he', div_mul_div_cancel₀ hi.ne']

lemma polynomial_growth (P : Polynomial ℤ) (hd : 2 ≤ P.natDegree) (ha : 0 < P.leadingCoeff) :
    Growing (polynomial P) ∧
    Tendsto (fun n => (polynomial P n : ℝ) ^ (1/(P.natDegree : ℝ)) / n)
      atTop (𝓝 ((P.leadingCoeff : ℝ) ^ (1/(P.natDegree : ℝ)))) := by
  let f := Int.castRingHom ℝ
  have hf : Function.Injective f := Int.cast_injective
  have h := polynomial_growth' (u := fun n => P.eval ((n:ℤ)+1)) (P.map f)
    (by rw [Polynomial.natDegree_map_eq_of_injective hf]; exact hd)
    (by rw [Polynomial.leadingCoeff_map_of_injective hf]; exact Int.cast_pos.mpr ha)
    (by
      intro n
      have H := Polynomial.eval_map_apply (p := P) f ((n:ℤ)+1)
      simpa [f] using H.symm)
  rw [Polynomial.natDegree_map_eq_of_injective hf, Polynomial.leadingCoeff_map_of_injective hf] at h
  exact h

lemma log_of_root {t : ℕ → ℕ} {d a : ℝ} (hd : 0 < d) (ha : 0 < a)
    (h : Tendsto (fun n => (t n : ℝ) ^ (1/d) / n) atTop (𝓝 a)) :
    Tendsto (fun n => log (t n) / log n) atTop (𝓝 d) := by
  have hl : Tendsto (fun n => log ((t n : ℝ) ^ (1/d)) / log n) atTop (𝓝 1) := by
    apply ratio_one (c := log a) _ log_top
    refine (h.log ha.ne').congr' ?_
    filter_upwards [h.eventually_ne ha.ne', eventually_gt_atTop 0] with i hi hi'
    exact Real.log_div (fun he => hi (by rw [he, zero_div])) (by positivity)
  have H := hl.const_mul d
  rw [mul_one] at H
  refine H.congr' ?_
  filter_upwards [h.eventually_ne ha.ne'] with i hi
  have hp : 0 < (t i : ℝ) := lt_of_le_of_ne (by positivity) fun he =>
    hi (by rw [← he, Real.zero_rpow (by positivity), zero_div])
  rw [Real.log_rpow hp]
  field_simp

theorem polynomial_count (P : Polynomial ℤ) (hd : 2 ≤ P.natDegree)
    (ha : 0 < P.leadingCoeff) :
    ∀ᵐ ω ∂law, Tendsto (fun n => count (polynomial P) ω n /
      (n / ((P.natDegree : ℝ) * log n))) atTop (𝓝 1) := by
  obtain ⟨hg,hr⟩ := polynomial_growth P hd ha
  have hd' : (0:ℝ) < P.natDegree := Nat.cast_pos.mpr (by omega)
  exact polynomial_count_of_log hg hd' (log_of_root hd' (by positivity) hr)

end Hawkins
