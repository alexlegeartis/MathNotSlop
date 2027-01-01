import Realize
import UniquePrior
open scoped BigOperators ComplexConjugate
open MeasureTheory Set
namespace Codiff
noncomputable section

def Occurs (m : ℕ) (μ : Measure Circle) : Prop :=
  ∃ P : IDLaw ℤ, Class m P ∧ ∀ h : ℤ, momentZ μ h=cod P 0 h

def ConeDensity (m : ℕ) (μ : Measure Circle) : Prop :=
  ∃ (t : Fin (2*m+1)→ℝ) (v : Fin (2*m+1)→Vec m),
    (∀ l, 0≤t l) ∧ (∀ l, RealVec (v l) ∨ Circ (v l)) ∧
    μ=spectral haarCircle (density t v)

/-- Exact equality of all positive Fourier moments with actual process codifference
from compressed c0,..,cm and the vanishing tail. -/
theorem compressed_moments {m : ℕ} (P : IDLaw ℤ) {B : ℝ} (hB : cod P 0 0=(B:ℂ))
    (hTail : ∀ h : ℕ, m<h → cod P 0 (h:ℤ)=0)
    (t : Fin (2*m+1)→ℝ) (v : Fin (2*m+1)→Vec m) (ht : ∀ l, 0≤t l)
    (hB' : B = ∑ l,t l*mass (v l))
    (hD : processData m P=∑ l,t l • dat (v l)) :
    ∀ h : ℕ, momentZ (spectral haarCircle (density t v)) (h:ℤ)=cod P 0 (h:ℤ) := by
  intro h
  rw [density_lag t v ht h]
  rcases Nat.eq_zero_or_pos h with rfl|hp
  · rw [Nat.cast_zero,hB,hB',Complex.ofReal_sum]
    simp [lag_zero]
  · by_cases hle : h≤m
    · let k : Fin m := ⟨h-1,by omega⟩
      have hh : k.val+1=h := by dsimp [k]; omega
      have H := congrFun hD k
      simp only [processData, Finset.sum_apply,Pi.smul_apply,Complex.real_smul,dat] at H
      rw [hh] at H
      exact H.symm
    · rw [hTail h (by omega)]
      apply Finset.sum_eq_zero
      intro l hl
      rw [lag_large (v l) (by omega),mul_zero]

theorem cod_all_pos {μ : Measure Circle} {P : IDLaw ℤ} (hP : Stationary P)
    (h : ∀ n : ℕ, momentZ μ (n:ℤ)=cod P 0 (n:ℤ)) :
    ∀ n : ℤ, momentZ μ n=cod P 0 n := by
  intro n
  cases n with
  | ofNat k => exact h k
  | negSucc k =>
    change momentZ μ (-((k+1:ℕ):ℤ))=cod P 0 (-((k+1:ℕ):ℤ))
    rw [moment_neg,cod_neg P hP,h]

/-- Every actual process possesses a nonnegative finite squared-polynomial
spectral density. This also establishes spectral measure existence here,
without assuming Herglotz for these processes. -/
theorem every_process_spectrum (hh : HHPrior) (lk : LKPrior) {m : ℕ}
    (P : IDLaw ℤ) (hP : Class m P) :
    ∃ (t : Fin (2*m+1)→ℝ) (v : Fin (2*m+1)→Vec m),
      (∀ l,0≤t l) ∧ (∀ l,RealVec (v l) ∨ Circ (v l)) ∧
      ∀ n : ℤ, momentZ (spectral haarCircle (density t v)) n=cod P 0 n := by
  obtain ⟨B,hB,HC,hTail⟩ := necessary_coeff hh lk P hP
  obtain ⟨t,v,ht,hv,hB',hD⟩ := HC
  exact ⟨t,v,ht,hv,cod_all_pos hP.1 (compressed_moments P hB hTail t v ht hB' hD)⟩

/-- Literal if-and-only-if for finite positive Borel measures, not just
a set of formal Fourier coefficients. -/
theorem harrelson_houdre (hh : HHPrior) (lk : LKPrior)
    (gen : FiniteGenPrior) (uq : FourierUnique)
    (m : ℕ) (μ : Measure Circle) [IsFiniteMeasure μ] :
    Occurs m μ ↔ ConeDensity m μ := by
  constructor
  · rintro ⟨P,hP,hμ⟩
    obtain ⟨t,v,ht,hv,he⟩ := every_process_spectrum hh lk P hP
    exact ⟨t,v,ht,hv,uq μ _ inferInstance (finite_density t v) (fun n => (hμ n).trans (he n).symm)⟩
  · rintro ⟨t,v,ht,hv,rfl⟩
    obtain ⟨G,a,x,r,hG,he⟩ := finite_realization gen t v ht hv
    obtain ⟨P,hP,hMA⟩ := hh.2 m G
    exact ⟨P,hP,cod_all_pos hP.1 (fun n => (density_lag t v ht n).trans (lag_finite hMA t v he n).symm)⟩

/-- The converse with its actual generator (at most 2m+1 jump vectors),
including the finite moving-average realization, not merely codifference equality. -/
theorem realization_with_generator (hh : HHPrior) (gen : FiniteGenPrior)
    {m : ℕ} {μ : Measure Circle} (H : ConeDensity m μ) :
    ∃ (P : IDLaw ℤ) (G : IDLaw (Fin (m+1))) (a x : Fin (2*m+1)→RVec m)
      (r : Fin (2*m+1)→ℝ),
      Class m P ∧ MAExp m P G ∧ FiniteGenerator G a x r ∧
      (∀ n : ℤ, momentZ μ n=cod P 0 n) := by
  obtain ⟨t,v,ht,hv,rfl⟩ := H
  obtain ⟨G,a,x,r,hG,he⟩ := finite_realization gen t v ht hv
  obtain ⟨P,hP,hMA⟩ := hh.2 m G
  exact ⟨P,G,a,x,r,hP,hMA,hG,cod_all_pos hP.1
    (fun n => (density_lag t v ht n).trans (lag_finite hMA t v he n).symm)⟩

end
end Codiff
