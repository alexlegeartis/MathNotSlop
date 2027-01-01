import Analytic
import CapOverlap
import Unitary
import RelativeBoundary
open Set
open scoped BigOperators
namespace Borsuk8

theorem invariant_analytic (spectral : SpectralTheorem) (ext : ExtendUnit)
    (S : Set Mat) (hV : S ⊆ V) (hInv : Invariant S)
    (d : ℝ) (hd : SqDiameter S d) (hdp : 0 < d) : SmallCover S 9 d := by
  let Q := closure S
  have hQV : Q ⊆ V := closure_minimal hV V_closed
  have hq := closure_bound hd.1
  have hQc : IsCompact Q := compact_of_closed_bound isClosed_closure hq
  obtain ⟨k,hk⟩ := choose_end unitary_equivalence (invariant_closure hInv) hq hdp
  obtain ⟨T,hT,hT1,c,hc,hcover⟩ := analytic_nine_caps
  apply cover_subset (T := Q) subset_closure
  refine ⟨fun i => Lift Q (Cap (c i) T) k, cap_lift_covers spectral hQV hcover k, ?_⟩
  intro i
  apply compact_strict (Lift_compact hQc (Cap_closed _ _) k)
  rintro A ⟨⟨a,U⟩,⟨ha,hU,hA,hcapA⟩,rfl⟩ B ⟨⟨b,W⟩,⟨hb,hW,hB,hcapB⟩,rfl⟩
  have hle := hq _ hA _ hB
  refine lt_of_le_of_ne hle ?_
  intro h
  have hz := hk a b U W ha hb hU hW hA hB h
  have hov := cap_overlap_general ext hT hT1.le hcapA.1 hcapB.1 (hc i) hcapA.2 hcapB.2
  rw [hz] at hov
  nlinarith [sq_pos_of_pos (show 0<2*T-1 by linarith)]

theorem positive_diameter_exists (S : Set Mat) {M : ℝ} (hM : sqBound S M)
    (hN : ∃ A∈S, ∃ B∈S, A≠B) : ∃ d : ℝ, SqDiameter S d ∧ 0<d := by
  obtain ⟨A,hA,B,hB,hNe⟩ := hN
  let D : Set ℝ := {r | ∃ U∈S, ∃ W∈S, r=sq U W}
  have hbdd : BddAbove D := ⟨M,by rintro r ⟨U,hU,W,hW,rfl⟩; exact hM U hU W hW⟩
  have hmem : sq A B ∈ D := ⟨A,hA,B,hB,rfl⟩
  refine ⟨sSup D,⟨?_,?_⟩,?_⟩
  · intro U hU W hW
    exact le_csSup hbdd ⟨U,hU,W,hW,rfl⟩
  · intro t ht
    obtain ⟨r,⟨U,hU,W,hW,rfl⟩,hr⟩ := exists_lt_of_lt_csSup ⟨sq A B,hmem⟩ ht
    exact ⟨U,hU,W,hW,hr⟩
  · exact lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg A B) (Ne.symm (fun h => hNe (sq_eq_zero h)))) (le_csSup hbdd hmem)

def PartitionSmall (S : Set Mat) (n : ℕ) (d : ℝ) : Prop :=
  ∃ C : Fin n → Set Mat, (⋃ i,C i) = S ∧
    (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧ ∀ i, ∃ r < d, sqBound (C i) r

theorem borsuk_unitary (spectral : SpectralTheorem) (ext : ExtendUnit)
    (S : Set Mat) (hV : S ⊆ V) (hInv : Invariant S)
    (d : ℝ) (hd : SqDiameter S d) (hdp : 0 < d) : PartitionSmall S 9 d :=
  cover_partition (invariant_analytic spectral ext S hV hInv d hd hdp)

theorem borsuk_unitary_bounded (spectral : SpectralTheorem) (ext : ExtendUnit)
    (S : Set Mat) (hV : S ⊆ V) (hInv : Invariant S)
    (hb : ∃ M, sqBound S M) (hN : ∃ A∈S, ∃ B∈S, A≠B) :
    ∃ d : ℝ, SqDiameter S d ∧ 0<d ∧ PartitionSmall S 9 d := by
  obtain ⟨M,hM⟩ := hb
  obtain ⟨d,hd,hpos⟩ := positive_diameter_exists S hM hN
  exact ⟨d,hd,hpos,borsuk_unitary spectral ext S hV hInv d hd hpos⟩

theorem cover_pad {S : Set Mat} {m n : ℕ} {d : ℝ} (hmn : m≤n)
    (h : SmallCover S m d) : SmallCover S n d := by
  classical
  obtain ⟨C,hC,hb⟩ := h
  let D : Fin n→Set Mat := fun i=>if hi:i.val<m then C ⟨i.val,hi⟩ else ∅
  refine ⟨D,?_,?_⟩
  · intro A hA
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hC hA)
    refine mem_iUnion.mpr ⟨⟨i.val,lt_of_lt_of_le i.isLt hmn⟩,?_⟩
    simpa [D,i.isLt] using hi
  · intro i
    by_cases hi : i.val<m
    · simpa [D,hi] using hb ⟨i.val,hi⟩
    · refine ⟨d-1,by linarith,?_⟩
      simp [D,hi,sqBound]

def ExactNine (S : Set Mat) (d : ℝ) : Prop :=
  PartitionSmall S 9 d ∧ ∀ m<9, ¬ SmallCover S m d

theorem X_exact_nine (spectral : SpectralTheorem) (ext : ExtendUnit)
    (caps : PriorCaps) (lower : PriorLower) : SqDiameter X 2 ∧ ExactNine X 2 := by
  have hk := (K_exact_nine spectral ext caps (cap_overlap_known ext) lower).1
  refine ⟨X_diameter ext, cover_partition (cover_subset (X_sub_K ext) hk),?_⟩
  intro m hm hc
  exact lower (cover_pad (show m≤8 by omega) hc)

theorem completion_exact (spectral : SpectralTheorem) (ext : ExtendUnit)
    (caps : PriorCaps) (lower : PriorLower) :
    IsCompact K ∧ Complete2 K ∧ X ⊆ K ∧
    (∀ S : Set Mat, X⊆S → Complete2 S → S=K) ∧
    (∃ C : Fin 9→Set Mat, K⊆⋃ i,C i ∧ ∀ i, IsCompact (C i) ∧ C i⊆K ∧ sqBound (C i) (2-1/3200)) ∧
    ExactNine K 2 := by
  obtain ⟨hK,hX,huniq⟩ := K_unique_completion spectral ext
  obtain ⟨h9,h8⟩ := K_exact_nine spectral ext caps (cap_overlap_known ext) lower
  refine ⟨K_compact spectral ext,hK,hX,huniq,K_gap_cover spectral ext caps (cap_overlap_known ext),
    cover_partition h9,?_⟩
  intro m hm hc
  exact h8 (cover_pad (show m≤8 by omega) hc)

theorem near_extension (spectral : SpectralTheorem) (ext : ExtendUnit) (caps : PriorCaps)
    (S : Set Mat) (hV : S⊆V) (hX : X⊆S) (d : ℝ) (hd : SqDiameter S d)
    (hdmax : d ≤ 2+1/10000) : PartitionSmall S 9 d :=
  cover_partition (near_nine spectral ext caps (cap_overlap_known ext) hV hX hd hdmax)

-- Exact principal claims and all proof dependencies.
#print axioms analytic_nine_caps
#print axioms bank_strict_exists
#print axioms phase_equality
#print axioms no_near_bad
#print axioms unitary_equivalence
#print axioms cap_overlap_general
#print axioms parseval
#print axioms sp_dist
#print axioms ds_decomp
#print axioms equal_internal_unique
#print axioms choose_end
#print axioms borsuk_unitary
#print axioms borsuk_unitary_bounded
#print axioms point_dist
#print axioms sp_point_min
#print axioms K_criterion
#print axioms boundary_data
#print axioms radial_boundary
#print axioms K_diameter
#print axioms K_unique_completion
#print axioms boundary_contact_iff
#print axioms zero_interior
#print axioms diameter_pair_boundary
#print axioms boundary_partner
#print axioms K_gap_cover
#print axioms X_exact_nine
#print axioms completion_exact
#print axioms near_extension

end Borsuk8
