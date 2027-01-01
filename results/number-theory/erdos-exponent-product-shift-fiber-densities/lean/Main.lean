import Companions
import Vectors

open Finset Nat Filter
open scoped BigOperators Topology
namespace ErdosShift

-- Literal exponent product: every prime in the support has positive valuation.
theorem d0_exact (n : ℕ) : d0 n = ∏ p∈n.primeFactors, n.factorization p := by
  unfold d0
  apply Finset.prod_congr rfl
  intro p hp
  rw [← Nat.support_factorization] at hp
  have hh : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  exact max_eq_right (by omega)

-- The finite range in the definition of the fibre loses no positive preimage.
theorem exact_preimages {m n : ℕ} :
    n∈fibre m ↔ 0<n ∧ n+(∏ p∈n.primeFactors,n.factorization p)=m := by
  rw [mem_fibre,← d0_exact]
  change n<m ∧ 0<n ∧ shift n=m ↔ 0<n ∧ shift n=m
  exact ⟨And.right,fun h=>⟨by have := shift_lt n; omega,h⟩⟩

theorem sample_interval_card (X : ℕ) (P : ℕ→Prop) :
    (sample X P).card = (by classical exact ((Finset.Icc 1 X).filter P).card) := by
  classical
  apply Finset.card_bij (fun n _=>n+1)
  · intro n hn
    rw [mem_sample] at hn
    simp only [Finset.mem_filter,Finset.mem_Icc]
    exact ⟨⟨by omega,by omega⟩,hn.2⟩
  · intro a ha b hb he
    omega
  · intro m hm
    simp only [Finset.mem_filter,Finset.mem_Icc] at hm
    refine ⟨m-1,?_,by omega⟩
    rw [mem_sample]
    exact ⟨by omega,by simpa [show m-1+1=m by omega] using hm.2⟩

noncomputable def literalCount (m : ℕ) : ℕ := ((range m).filter (fun n =>
    0<n ∧ n+(∏ p∈n.primeFactors,n.factorization p)=m)).card

theorem literalCount_eq (m : ℕ) : literalCount m=R m := by
  unfold literalCount R
  apply congrArg Finset.card
  ext n
  rw [Finset.mem_filter,Finset.mem_range,mem_fibre,←d0_exact]
  rfl

noncomputable def literalFreq (X i : ℕ) : ℝ := by
  classical
  exact ((Finset.Icc 1 X).filter (fun m=>literalCount m=i)).card/(X:ℝ)

theorem literalFreq_eq (X i : ℕ) : literalFreq X i=freq X (fun m=>R m=i) := by
  unfold literalFreq
  rw [freq_card, sample_interval_card]
  apply congrArg (fun S : Finset ℕ => (S.card:ℝ)/(X:ℝ))
  ext m
  simp only [Finset.mem_filter,literalCount_eq]

-- Full statement of the final paragraph of Erdős (1979), with literal positive
-- integer natural-density counts and all indices i including zero.
theorem original_expanded :
    ∃ β : ℕ→ℝ,
      (∀ i, Tendsto (fun X=>literalFreq X i) atTop (𝓝 (β i)) ∧ 0<β i) ∧ HasSum β 1 := by
  refine ⟨beta,fun i=>⟨?_,beta_positive i⟩,beta_hasSum⟩
  simp_rw [literalFreq_eq]
  exact beta_density i

-- Companions: full moment convergence, first moment exactly one, and
-- normalized finite joint laws for the vector of offset values.
theorem all_companions :
    (∀ s, Tendsto (fun X=>avg X (fun m=>(R m:ℝ)^s)) atTop
      (𝓝 (∑' i : ℕ,(i:ℝ)^s*beta i))) ∧
    (∑' i : ℕ,(i:ℝ)*beta i)=1 ∧
    (∀ K, (∀ t, HasDensity (fun m=>valVector K m=t) (tupleBeta K t)) ∧ HasSum (tupleBeta K) 1) :=
  ⟨moment_limit,beta_mean_one,fun K=>⟨tupleBeta_density K,tupleBeta_hasSum K⟩⟩

#check d0_exact
#check exact_preimages
#check sample_interval_card
#check literalFreq_eq
#check original_expanded
#check uniform_moment
#check beta_density
#check beta_hasSum
#check beta_positive
#check erdos_1979
#check R_tail
#check beta_tail
#check moment_limit
#check beta_mean_one
#check tupleBeta_density
#check tupleBeta_hasSum
#check all_companions

#print axioms d0_exact
#print axioms exact_preimages
#print axioms sample_interval_card
#print axioms d0_cube
#print axioms fibre_offsets
#print axioms uniform_moment
#print axioms cap_eq
#print axioms finite_pattern_density
#print axioms beta_density
#print axioms beta_hasSum
#print axioms residues_density
#print axioms conditioned_vcap_mean
#print axioms localMean_assigned
#print axioms gamma_bound
#print axioms gamma_split_bound
#print axioms initialBad_event_upper
#print axioms plan_offsets
#print axioms positive_for_desired
#print axioms beta_positive
#print axioms erdos_1979
#print axioms original_expanded
#print axioms R_tail
#print axioms beta_tail
#print axioms moment_limit
#print axioms beta_mean_one
#print axioms vector_event_density
#print axioms tupleBeta_density
#print axioms tupleBeta_hasSum
#print axioms all_companions
end ErdosShift
