import ChainEnergy

open Matrix BigOperators SimpleGraph
namespace ACH
noncomputable section

/-- The source's connected r-cyclic condition, namely edge count
(order−1+r). The equivalent additive form avoids natural subtraction
at order zero. -/
def RCyclic {V : Type*} (r : ℕ) (G : SimpleGraph V) : Prop :=
  G.Connected ∧ Nat.card G.edgeSet+1=Nat.card V+r

theorem chain_rcyclic (r l : ℕ) (hl : 0<l) : RCyclic r (chainGraph r l) := by
  refine ⟨chain_connected r l hl,?_⟩
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,chain_edge_card r l hl,vertex_card]
  omega

theorem hub_rcyclic (r l : ℕ) (hl : 0<l) : RCyclic r (hubGraph r l) := by
  refine ⟨hub_connected r l hl,?_⟩
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,hub_edge_card r l hl,vertex_card]
  omega

/-- Exact numerical energy-gap function of the published theorem. -/
def gap (r : ℕ) : ℝ :=
  2*(hubQ r:ℝ)*gamma-2*(Real.sqrt (hubP r)+Real.sqrt (hubQ r))

theorem gap_positive (r : ℕ) (hr : 256≤r) : 0<gap r := by
  exact strict_gap r hr

/-- The full all-r, all-n energy inequality for the actual
connected chain and conjectured balanced hub graphs. -/
theorem actual_energy_gap (r l : ℕ) (hr : 256≤r) (hl : 0<l) :
    gap r≤graphEnergy (chainGraph r l)-graphEnergy (hubGraph r l) := by
  have hG := chain_energy_lower r l
  have hF := hub_energy_upper r l (by omega) hl
  unfold gap hubQ at *
  linarith

theorem actual_energy_strict (r l : ℕ) (hr : 256≤r) (hl : 0<l) :
    graphEnergy (hubGraph r l)<graphEnergy (chainGraph r l) := by
  have h1 := actual_energy_gap r l hr hl
  have h2 := gap_positive r hr
  linarith

/-- An explicit uniform linear-minus-square-root lower estimate,
which implies the paper's stated gamma*r−O(sqrt r) gain. -/
theorem linear_gap_estimate (r l : ℕ) (hr : 256≤r) (hl : 0<l) :
    gamma*(r:ℝ)-gamma-2*Real.sqrt (2*(r:ℝ))≤
      graphEnergy (chainGraph r l)-graphEnergy (hubGraph r l) := by
  have h := actual_energy_gap r l hr hl
  have hg : 0≤gamma := by linarith [gamma_gt]
  have hq : (r:ℝ)≤2*(hubQ r:ℝ)+1 := by exact_mod_cast (show r≤2*hubQ r+1 by unfold hubQ; omega)
  have hl' := mul_le_mul_of_nonneg_right hq hg
  have hsum := sqrt_sum_le_sqrt_twice (hubP r) (hubQ r)
  have he : (hubP r:ℝ)+(hubQ r:ℝ)=(r:ℝ) := by exact_mod_cast hub_split r
  rw [he] at hsum
  unfold gap at h
  linarith

/-- All principal theorem conditions, on the paper's n−6r length
path, including the actual finite order and multicyclic condition. -/
theorem all_orders_counterexample (r n : ℕ) (hr : 256≤r) (hn : 6*r+4≤n) :
    let l := n-6*r
    Fintype.card (Vertex r l)=n ∧
    RCyclic r (chainGraph r l) ∧ RCyclic r (hubGraph r l) ∧
    (chainGraph r l).IsBipartite ∧
    (∀ v : Vertex r l,(chainGraph r l).degree v≤3) ∧
    gap r≤graphEnergy (chainGraph r l)-graphEnergy (hubGraph r l) ∧
    0<gap r := by
  dsimp only
  have hl : 0<n-6*r := by omega
  exact ⟨by rw [vertex_card]; omega,chain_rcyclic r _ hl,hub_rcyclic r _ hl,
    chain_bipartite r _,chain_degree_le_three r _ hl,actual_energy_gap r _ hr hl,
    gap_positive r hr⟩

/-- The literal original upper-bound assertion, on a fixed labelling
of the n-vertex set. Every n-vertex graph can be relabelled to this
type, and energy_reindex proves relabelling invariance. Refuting the
inequality already refutes its unique-maximizer clause. -/
def OriginalConjecture : Prop :=
  ∀ r n : ℕ, 0<r → 6*r+4≤n →
    ∀ G : SimpleGraph (Vertex r (n-6*r)), RCyclic r G →
      graphEnergy G≤graphEnergy (hubGraph r (n-6*r))

theorem original_conjecture_false : ¬OriginalConjecture := by
  intro hc
  have h := hc 256 1540 (by decide) (by decide)
    (chainGraph 256 (1540-6*256)) (chain_rcyclic 256 (1540-6*256) (by decide))
  exact (not_le_of_gt (actual_energy_strict 256 (1540-6*256) (by decide) (by decide))) h

theorem explicit_counterexample :
    Fintype.card (Vertex 256 4)=1540 ∧ RCyclic 256 (chainGraph 256 4) ∧
    graphEnergy (hubGraph 256 4)<graphEnergy (chainGraph 256 4) := by
  exact ⟨by rw [vertex_card],chain_rcyclic 256 4 (by decide),
    actual_energy_strict 256 4 (by decide) (by decide)⟩

#print axioms chain_rcyclic
#print axioms actual_energy_gap
#print axioms all_orders_counterexample
#print axioms original_conjecture_false
#print axioms explicit_counterexample
end
end ACH
