import Hawkins.Applications

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology
namespace Hawkins

open Real (log)

/-- It is enough that the polynomial take integral values on positive integers. -/
def IntegerValued (P : Polynomial ℚ) : Prop := ∀ i : ℕ, ∃ z : ℤ, P.eval ((i:ℚ)+1) = z

/-- Used under IntegerValued, so rounding has no effect. -/
def rationalPolynomial (P : Polynomial ℚ) (i : ℕ) : ℕ :=
  (⌊P.eval ((i:ℚ)+1)⌋ : ℤ).toNat

lemma rational_growth (P : Polynomial ℚ) (hP : IntegerValued P)
    (hd : 2 ≤ P.natDegree) (ha : 0 < P.leadingCoeff) :
    Growing (rationalPolynomial P) ∧
    Tendsto (fun n => (rationalPolynomial P n : ℝ) ^ (1/(P.natDegree : ℝ)) / n)
      atTop (𝓝 ((P.leadingCoeff : ℝ) ^ (1/(P.natDegree : ℝ)))) := by
  let f := Rat.castHom ℝ
  have hf : Function.Injective f := Rat.cast_injective
  have h := polynomial_growth' (u := fun n => ⌊P.eval ((n:ℚ)+1)⌋) (P.map f)
    (by rw [Polynomial.natDegree_map_eq_of_injective hf]; exact hd)
    (by rw [Polynomial.leadingCoeff_map_of_injective hf]; exact Rat.cast_pos.mpr ha)
    (by
      intro n
      obtain ⟨z,hz⟩ := hP n
      have H := Polynomial.eval_map_apply (p := P) f ((n:ℚ)+1)
      dsimp only
      rw [hz] at H ⊢
      simpa [f] using H.symm)
  rw [Polynomial.natDegree_map_eq_of_injective hf, Polynomial.leadingCoeff_map_of_injective hf] at h
  exact h

theorem integer_valued_counts : ∀ᵐ ω ∂law, ∀ P : Polynomial ℚ,
    IntegerValued P → 2 ≤ P.natDegree → 0 < P.leadingCoeff →
    Tendsto (fun n => count (rationalPolynomial P) ω n / (n / ((P.natDegree:ℝ) * log n)))
      atTop (𝓝 1) ∧
    Tendsto (fun x => ((values (rationalPolynomial P) ω x).card : ℝ) /
      ((x:ℝ) ^ (1/(P.natDegree:ℝ)) /
        ((P.leadingCoeff:ℝ) ^ (1/(P.natDegree:ℝ)) * log x))) atTop (𝓝 1) := by
  letI : Countable (Polynomial ℚ) :=
    @Function.Injective.countable _ (ℕ →₀ ℚ) _ _ (Polynomial.toFinsuppIso ℚ).injective
  apply ae_all_iff.mpr
  intro P
  by_cases hp : IntegerValued P ∧ 2 ≤ P.natDegree ∧ 0 < P.leadingCoeff
  · obtain ⟨hg,hr⟩ := rational_growth P hp.1 hp.2.1 hp.2.2
    have hd : (0:ℝ) < P.natDegree := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hp.2.1)
    have ha : (0:ℝ) < (P.leadingCoeff:ℝ) ^ (1/(P.natDegree:ℝ)) :=
      Real.rpow_pos_of_pos (Rat.cast_pos.mpr hp.2.2) _
    filter_upwards [polynomial_count_of_log hg hd (log_of_root hd ha hr),
      power_values hg hd ha hr] with ω h₁ h₂ using fun _ _ _ => ⟨h₁,h₂⟩
  · exact ae_of_all _ fun _ h₁ h₂ h₃ => (hp ⟨h₁,h₂,h₃⟩).elim

lemma finite_positive_indices {u : ℕ → ℝ} (hu : Tendsto u atTop atBot) :
    {i | 0 < u i}.Finite := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hu.eventually_lt_atBot 0)
  exact (Set.finite_Iio k).subset (fun i hi => lt_of_not_ge (fun h => (hk i h).not_ge hi.le))

/-- With negative leading coefficient there are only finitely many positive arguments
giving positive values, even before sieving. -/
theorem polynomial_negative (P : Polynomial ℤ) (hd : 2 ≤ P.natDegree) (ha : P.leadingCoeff < 0) :
    {i : ℕ | 0 < P.eval ((i:ℤ)+1)}.Finite := by
  let f := Int.castRingHom ℝ
  have hf : Function.Injective f := Int.cast_injective
  have h := (P.map f).tendsto_atBot_of_leadingCoeff_nonpos
    (by rw [← Polynomial.natDegree_pos_iff_degree_pos, Polynomial.natDegree_map_eq_of_injective hf]
        omega)
    (by rw [Polynomial.leadingCoeff_map_of_injective hf]; exact Int.cast_nonpos.mpr ha.le)
  have ht : Tendsto (fun n : ℕ => ((n+1 : ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  apply (finite_positive_indices (h.comp ht)).subset
  intro i hi
  have He := Polynomial.eval_map_apply (p := P) f ((i:ℤ)+1)
  have hp : (0:ℝ) < (P.map f).eval (f ((i:ℤ)+1)) := He.symm ▸ (Int.cast_pos.mpr hi)
  simpa [Function.comp_def, f] using hp

theorem rational_negative (P : Polynomial ℚ) (hd : 2 ≤ P.natDegree) (ha : P.leadingCoeff < 0) :
    {i : ℕ | 0 < P.eval ((i:ℚ)+1)}.Finite := by
  let f := Rat.castHom ℝ
  have hf : Function.Injective f := Rat.cast_injective
  have h := (P.map f).tendsto_atBot_of_leadingCoeff_nonpos
    (by rw [← Polynomial.natDegree_pos_iff_degree_pos, Polynomial.natDegree_map_eq_of_injective hf]
        omega)
    (by rw [Polynomial.leadingCoeff_map_of_injective hf]; exact Rat.cast_nonpos.mpr ha.le)
  have ht : Tendsto (fun n : ℕ => ((n+1 : ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  apply (finite_positive_indices (h.comp ht)).subset
  intro i hi
  have He := Polynomial.eval_map_apply (p := P) f ((i:ℚ)+1)
  have hp : (0:ℝ) < (P.map f).eval (f ((i:ℚ)+1)) := He.symm ▸ (Rat.cast_pos.mpr hi)
  simpa [Function.comp_def, f] using hp

end Hawkins
