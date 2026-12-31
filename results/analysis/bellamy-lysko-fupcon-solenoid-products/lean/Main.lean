import PrimeScope

set_option autoImplicit false
noncomputable section
namespace Solenoid
universe u

/-- All claims in the pinned note: actual graph counterexample with
nonhomeomorphic stationary solenoids, complete arbitrary-product
prime-tail criterion, and stationary integer specialization. Only
the earlier topological classification is an explicit typed input
for nonhomeomorphism; the FUPCON classification is unconditional. -/
theorem verified_Bellamy_Lysko (H:HomeomorphismInvariant):
    (¬Nonempty (Sol six ≃ₜ Sol two)) ∧ ¬FupconPair (Sol six) (Sol two) ∧
    (∀ x:Sol six,∀ n:ℕ,coord n (sixToTwo x)=3^n • coord n x) ∧
    Function.Surjective sixToTwo ∧
    (∀ (I:Type u) (P:I→PrimeSeq),
      Fupcon (fun i=>primeChain (P i)) ↔ ∀ i j:I,i≠j→DisjointTails (P i) (P j)) ∧
    (∀ (I:Type u) (b:I→ℕ)(hb:∀ i,2≤b i),
      Fupcon (fun i=>geom (b i) (by have h:=hb i;omega))↔∀ i j:I,i≠j→Nat.Coprime (b i) (b j)) :=
  ⟨(literal_counterexample H).1,(literal_counterexample H).2,six_to_two_formula,
    factor_surj six two two_div_six,fun _ P=>literal_classification P,
    fun _ b hb=>stationary_classification b hb⟩

#check literal_counterexample
#check graph_obstruction
#check classification_gcd
#check classification_tail
#check literal_classification
#check stationary_classification
#print axioms literal_counterexample
#print axioms six_to_two_formula
#print axioms graph_obstruction
#print axioms common_quotient_obstruction
#print axioms full_winding
#print axioms coordinatewise_satisfaction
#print axioms satisfaction_stable
#print axioms finite_sufficient
#print axioms sufficient
#print axioms classification_gcd
#print axioms literal_classification
#print axioms stationary_classification
#print axioms verified_Bellamy_Lysko
end Solenoid
