/-
Full rank16 Lean formalization of the pinned 2012/13 multi-cycle
graph-energy conjecture counterexample, including every companion
assertion about the actual graph. See CROSSWALK.md.
-/
import Counterexample
import CactusExact
import StarExact

open Matrix BigOperators SimpleGraph
namespace ACH
noncomputable section

/-- The actual graph is a cactus in the stronger vertex-disjoint
geometric-cycle sense. -/
def VertexDisjointCactus (r l : ℕ) : Prop :=
  ∀ {u v : Vertex r l} (p : (chainGraph r l).Walk u u) (q : (chainGraph r l).Walk v v),
    p.IsCycle → q.IsCycle → walkEdgeSet p≠walkEdgeSet q →
    Disjoint {x | x∈p.support} {x | x∈q.support}

theorem chain_vertex_disjoint_cactus (r l : ℕ) : VertexDisjointCactus r l := by
  intro u v p q hp hq hn
  exact chain_distinct_cycles_disjoint p q hp hq hn

/-- Exact full theorem as printed in the note, with graph predicates
and actual geometric simple-cycle count fully proved. -/
theorem full_manuscript_theorem (r n : ℕ) (hr : 256≤r) (hn : 6*r+4≤n) :
    let l := n-6*r
    Fintype.card (Vertex r l)=n ∧
    RCyclic r (chainGraph r l) ∧ RCyclic r (hubGraph r l) ∧
    (chainGraph r l).IsBipartite ∧ VertexDisjointCactus r l ∧
    Nat.card (CycleSets r l)=r ∧
    (∀ v : Vertex r l,(chainGraph r l).degree v≤3) ∧
    (∃ v : Vertex r l,(chainGraph r l).degree v=3) ∧
    gap r≤graphEnergy (chainGraph r l)-graphEnergy (hubGraph r l) ∧
    0<gap r := by
  dsimp only
  have hl : 0<n-6*r := by omega
  obtain ⟨hv,hG,hF,hb,hd,hgap,hpos⟩ := all_orders_counterexample r n hr hn
  exact ⟨hv,hG,hF,hb,chain_vertex_disjoint_cactus r _,chain_exact_cycle_count r _,
    hd,chain_degree_three_attained r _ (by omega) hl,hgap,hpos⟩

/-- The exact energy of each of the two star adjacency matrices.
They have p and q leaf vertices, respectively, and isolated
ambient vertices do not change their energy. -/
theorem exact_two_star_energies (r l : ℕ) (hr : 2≤r) (hl : 0<l) :
    energy (starMatrix (hubCenterL r l hl) (leftLeaves r l))
      (starMatrix_hermitian (hubCenterL r l hl) (leftLeaves r l))=2*Real.sqrt (hubP r) ∧
    energy (starMatrix (hubCenterR r l hl) (rightLeaves r l))
      (starMatrix_hermitian (hubCenterR r l hl) (rightLeaves r l))=2*Real.sqrt (hubQ r) := by
  constructor
  · rw [star_energy_exact (hubCenterL r l hl) (leftLeaves r l) (path_not_leftLeaf _),leftLeaves_card r l hr]
  · rw [star_energy_exact (hubCenterR r l hl) (rightLeaves r l) (path_not_rightLeaf _),rightLeaves_card r l hr]

#print axioms ACH.spectral_decomp
#print axioms ACH.pair_le_energy
#print axioms ACH.energy_attained
#print axioms ACH.energy_triangle
#print axioms ACH.energy_of_decomp
#print axioms ACH.energy_reindex
#print axioms ACH.energy_blockDiagonal
#print axioms ACH.energy_pinching_lower
#print axioms ACH.B3_gram
#print axioms ACH.S3_square
#print axioms ACH.U3_orthogonal
#print axioms ACH.B3_polar
#print axioms ACH.cycle_energy
#print axioms ACH.rot_orthogonal
#print axioms ACH.rotation_trace
#print axioms ACH.paired_energy_lower
#print axioms ACH.chain_connected
#print axioms ACH.hub_connected
#print axioms ACH.chain_bipartite
#print axioms ACH.codeToEdge_bijective
#print axioms ACH.chain_edge_card
#print axioms ACH.hub_edge_card
#print axioms ACH.chain_degree_le_three
#print axioms ACH.chain_degree_three_attained
#print axioms ACH.cross_edge_bridge
#print axioms ACH.cycle_confined
#print axioms ACH.cycle_edges_whole_block
#print axioms ACH.chain_exact_cycle_count
#print axioms ACH.chain_distinct_cycles_disjoint
#print axioms ACH.star_energy_exact
#print axioms ACH.graphEnergy_cycle
#print axioms ACH.base_energy
#print axioms ACH.hub_matrix_split
#print axioms ACH.exact_two_star_energies
#print axioms ACH.hub_energy_upper
#print axioms ACH.chain_pair_block
#print axioms ACH.chain_energy_lower
#print axioms ACH.strict_gap
#print axioms ACH.actual_energy_gap
#print axioms ACH.linear_gap_estimate
#print axioms ACH.full_manuscript_theorem
#print axioms ACH.original_conjecture_false
#print axioms ACH.explicit_counterexample
end
end ACH
