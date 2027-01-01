import General
import Density
import Nondiscrete
open Set Topology
namespace Dales
noncomputable section
/-- Dales, Open Problems (1989), p.354, Problem 2, negative answer, with
arbitrarily close positive witnesses and a norm-dense algebraic prime ideal.
The three inputs are classical Fourier representation, Wiener–Pitt, and Følner. -/
theorem dales_problem2 (hK : FourierInput ℤ) (hG : ∀ K : FourierKit ℤ, GrahamInput K)
    (hF : FolnerInput ℤ) (η : ℝ) (hη : 0<η) :
    ∃ a b : ℤ→ℂ, ∃ P : Set (ℤ→ℂ),
      a∈circleA ∧ b∈circleA ∧ PointwiseClose η a b ∧
      PrimeOn circleA P ∧ a∈P ∧ b∉P ∧ ¬AbsolutelyConvex circleA P ∧
      CircleL1Dense P ∧ ∃ (K : FourierKit ℤ) (I : Ideal K.B), P=coeffIdeal K.D I ∧
        (K.D.A:Set K.B) ⊆ closure ((K.D.A:Set K.B) ∩ (I:Set K.B)) := by
  obtain ⟨K⟩ := hK
  obtain ⟨a,b,P,ha,hb,hc,hP,haP,hbP,hnot,I,hI,hd⟩ := countable_actual K (wp_of_graham K (hG K)) hF hη
  have hDense : CircleL1Dense P := circle_dense_transfer (hI.symm ▸ actual_l1_dense K I hd)
  rw [← source_A]
  exact ⟨a,b,P,ha,hb,hc,hP,haP,hbP,hnot,hDense,K,I,hI,hd⟩

/-- Countably infinite discrete groups: positive witnesses and literal L¹-density. -/
theorem dales_countable_infinite {Γ : Type*} [AddCommGroup Γ] [Infinite Γ] [Countable Γ]
    (hK : FourierInput Γ) (hG : ∀ K : FourierKit Γ, GrahamInput K)
    (hF : FolnerInput Γ) (η : ℝ) (hη : 0<η) :
    ∃ a b : Γ→ℂ, ∃ P : Set (Γ→ℂ),
      a∈actualA Γ ∧ b∈actualA Γ ∧ PointwiseClose η a b ∧
      PrimeOn (actualA Γ) P ∧ a∈P ∧ b∉P ∧ ¬AbsolutelyConvex (actualA Γ) P ∧
      L1Dense Γ P := by
  obtain ⟨K⟩ := hK
  obtain ⟨a,b,P,ha,hb,hc,hP,haP,hbP,hnot,I,hI,hd⟩ :=
    countable_actual K (wp_of_graham K (hG K)) hF hη
  exact ⟨a,b,P,ha,hb,hc,hP,haP,hbP,hnot,hI.symm ▸ actual_l1_dense K I hd⟩

/-- All discrete abelian groups, including the finite case and the uncountable case.
The only subgroup-specific input is the classical restriction/zero-extension theorem. -/
theorem dales_discrete_abelian {Γ : Type*} [AddCommGroup Γ]
    (hK : FourierInput Γ) (hSub : SubgroupInputs Γ)
    (hKH : ∀ H : AddSubgroup Γ, FourierInput H)
    (hG : ∀ (H : AddSubgroup Γ) (KH : FourierKit H), GrahamInput KH)
    (hF : ∀ H : AddSubgroup Γ, FolnerInput H) :
    (∀ P : Set (Γ→ℂ), PrimeOn (actualA Γ) P → AbsolutelyConvex (actualA Γ) P) ↔ Finite Γ := by
  obtain ⟨K⟩ := hK
  exact classification K hSub hKH (fun H KH => wp_of_graham KH (hG H KH)) hF

end
end Dales
#print Dales.dales_problem2
#print Dales.dales_countable_infinite
#print Dales.dales_discrete_abelian
#print axioms Dales.dual_closed_range
#print axioms Dales.dual_nondiscrete
#print axioms Dales.chart_preserves
#print axioms Dales.realization_closed
#print axioms Dales.flatten
#print axioms Dales.block_growth
#print axioms Dales.choose_blocks
#print axioms Dales.filler
#print axioms Dales.construct_pair
#print axioms Dales.prime_separate
#print axioms Dales.dense_prime
#print axioms Dales.countable_actual
#print axioms Dales.actual_l1_dense
#print axioms Dales.circle_dense_transfer
#print axioms Dales.dales_countable_infinite
#print axioms Dales.classification
#print axioms Dales.dales_problem2
#print axioms Dales.dales_discrete_abelian
