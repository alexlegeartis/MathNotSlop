import Companions
namespace Spiral
open Set TopologicalSpace
noncomputable section

/-- The original uniform-neighborhood winding trap, now in the exact
normalized version of the source center formulation. -/
theorem source_uniform_trap {δ : ℝ} {s : Bool} (hV : Vdelta δ⊆V s)
    {n : ℕ} (hn : 2≤n) {D : Set H} (hD : IsConnected D)
    (hDδ : D⊆Vdelta δ) (hDX : D⊆Fullset)
    (hMeet : (D∩SourceW s n).Nonempty) : D⊆SourceW s n := by
  obtain ⟨A,hA,hW⟩ := hMeet
  have hw : (D∩Wclosed s n).Nonempty := ⟨A,hA,source_Wclosed hn hW⟩
  have H := winding_trap hn hD (hDδ.trans hV) hDX hw
  intro B hB
  exact Wclosed_source hn (hV (hDδ hB)) (H hB)

theorem source_approximants {δ : ℝ} (hδ : 0<δ) (hV : ∀ s : Bool, Vdelta δ⊆V s) :
    ∃ N : ℕ, ∀ s : Bool, ∀ m≥N,
      Iset s m⊆Vdelta δ ∧ Iset s m⊆SourceW s (m+1) := by
  obtain ⟨N0,H0⟩ := Iset_into_Vdelta false hδ
  obtain ⟨N1,H1⟩ := Iset_into_Vdelta true hδ
  refine ⟨max (max N0 N1) 1,?_⟩
  intro s m hm
  have h0 : N0≤m := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have h1 : N1≤m := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have hm1 : 1≤m := (le_max_right _ _).trans hm
  have H : Iset s m⊆Vdelta δ := by cases s; exact H0 _ h0; exact H1 _ h1
  exact ⟨H,fun A hA => Wclosed_source (by omega : 2≤m+1) (hV s (H hA)) (Iset_winding s m hA)⟩

/-- The named original example as an actual nonempty-closed-set hyperspace
of the Euclidean plane. Existing Kelley fact is the explicitly typed
2017 theorem; the counterexample is fully proved, not assumed. -/
theorem question4_4_witness (known : CV2017Kelley) :
    KelleyOpenSpace planeX ∧
    ¬ ∃ Y : Set (NonemptyCompacts planeX),
      IsCompact Y ∧ IsConnected Y ∧ connectedMembers planeX⊆Y ∧ SemiKelleySpace Y := by
  refine ⟨KelleySeq_to_open known,?_⟩
  rintro ⟨Y,_,_,hC,hY⟩
  exact plane_no_intermediate Y hC hY

theorem question4_7_negative : ¬ SemiKelleySpace (NonemptyCompacts planeX) :=
  plane_full_not_semikelley

/-- Exact all-intermediate result with the original specified X, without
using the external Kelley assertion for the new non-semi-Kelley result. -/
theorem every_intermediate_negative (Y : Set (NonemptyCompacts planeX))
    (hCY : connectedMembers planeX⊆Y) : ¬ SemiKelleySpace Y :=
  plane_no_intermediate Y hCY

theorem plane_full_continuum :
    CompactSpace (NonemptyCompacts planeX) ∧ ConnectedSpace (NonemptyCompacts planeX) := by
  letI : CompactSpace planeX := isCompact_iff_compactSpace.mp planeX_compact
  letI : ConnectedSpace Fullset := isConnected_iff_connectedSpace.mp Fullset_connected
  have h : ConnectedSpace (NonemptyCompacts planeX) :=
    (fullHomeo.symm.trans (ncHomeo planeHomeo)).connectedSpace_iff.mp inferInstance
  exact ⟨inferInstance,h⟩

#print axioms question4_4_witness
#print axioms question4_7_negative
#print axioms every_intermediate_negative
#print axioms exact_original_answers
#print axioms exact_plane_set
#print axioms plane_full_continuum
#print axioms source_uniform_trap
#print axioms source_approximants
#print axioms shortest_arc_spec
#print axioms center_cont
#print axioms center_representative_unique
#print axioms source_W_iff
#print axioms exists_source_delta
#print axioms K_compact
#print axioms K_connected
#print axioms Kside_closure
#print axioms closure_adds_exactly_M
#print axioms A_near_M
#print axioms B_near_M
#print axioms startLink_near_M
#print axioms endLink_near_M
#print axioms K_ring_iff
#print axioms Mset_nondegenerate
#print axioms disjoint_Msets
#print axioms link_start_intersection
#print axioms link_end_intersection
#print axioms bridge_interior_disjoint
#print axioms angleImage_dist_le
#print axioms II_MM_near
#print axioms maximal_mm
#print axioms KelleySeq_to_open
end
end Spiral
