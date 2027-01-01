import Restriction
import Semantics
import Intrinsic
import SemigroupModel
import Core
import FiniteMonoid

namespace Miller
universe u v

/-- Left acts are right acts of the opposite monoid. Coherence here
quantifies over arbitrary acts, not only finite or projective acts. -/
def Coherent (M : Type u) [Monoid M] : Prop :=
  RightCoherent.{u,v} M ∧ RightCoherent.{u,v} Mᵐᵒᵖ

theorem birow_coherence {M : Type u} [Monoid M] (D : BiRow M) :
    Coherent.{u,v} M :=
  ⟨right_coherent_shape D.rightShape,right_coherent_shape D.opposite.rightShape⟩

/-- Intrinsic version on S^1, with the original semigroup explicitly
specified by CoreData. No representation theorem needed. -/
theorem intrinsic_coherence {M : Type u} [Monoid M] {D : CoreData M}
    (H : CompletelyZeroSimple D) : Coherent.{u,v} M :=
  birow_coherence (intrinsicBiRow H)

/-- Main exact new result: arbitrary completely zero-simple semigroup,
with a new identity genuinely adjoined. Its conventional zero-simple
and minimal-ideal conditions are the actual CZeroSimple hypotheses on S. -/
theorem completely_zero_simple_adjoined_coherent {S : Type u} [Semigroup S]
    {Z : ZeroData S} (H : CZeroSimple Z) :
    Coherent.{u,v} (WithOne S) :=
  intrinsic_coherence ((adjoinedEmbedding Z).transfer H)

/-- If the completely zero-simple semigroup already has an identity,
S^1=S; this covers that case without additional restrictions. -/
theorem completely_zero_simple_existing_coherent {S : Type u} [Monoid S]
    {Z : ZeroData S} (H : CZeroSimple Z) :
    Coherent.{u,v} S :=
  intrinsic_coherence ((existingEmbedding Z).transfer H)

/-- Concrete regular Rees matrix version, arbitrary group and index
sets, exactly the products with zero and an adjoined identity. -/
theorem rees_matrix_coherent {G I L : Type u} [Group G]
    (P : L→I→Option G) (hr : RowRegular P) (hc : ColRegular P) :
    Coherent.{u,v} (R P) :=
  birow_coherence (reesBiRow P hr hc)

/-- The concrete matrix model if S itself already has the identity. -/
theorem rees_matrix_existing_coherent {G I L : Type u} [Group G]
    {P : L→I→Option G} (D : CoreId P)
    (hr : RowRegular P) (hc : ColRegular P) : Coherent.{u,v} (Core D) :=
  birow_coherence (coreBiRow D hr hc)

/-- The finite-monoid theorem handles the zero-only degeneracy, or
any finite semigroup after identity adjunction. -/
theorem finite_monoid_both {M : Type u} [Monoid M] [Finite M] :
    Coherent.{u,v} M := by
  refine ⟨finite_monoid_coherent,?_⟩
  let := Finite.of_injective (MulOpposite.unop : Mᵐᵒᵖ → M) MulOpposite.unop_injective
  exact finite_monoid_coherent

theorem finite_semigroup_adjoined_both {S : Type u} [Semigroup S] [Finite S] :
    Coherent.{u,v} (WithOne S) := by
  classical
  let := Fintype.ofFinite S
  let : Finite (WithOne S) := inferInstanceAs (Finite (Option S))
  exact finite_monoid_both

end Miller

#print axioms Miller.gen_act
#print axioms Miller.gen_map
#print axioms Miller.transfer
#print axioms Miller.normalize
#print axioms Miller.preimage_fg
#print axioms Miller.fp_comp_of_fg
#print axioms Miller.fp_quotient
#print axioms Miller.chain_restrict
#print axioms Miller.presented_restriction
#print axioms Miller.right_coherent_shape
#print axioms Miller.BiRow.rightShape
#print axioms Miller.BiRow.opposite
#print axioms Miller.generated_ideal
#print axioms Miller.return_right
#print axioms Miller.return_left
#print axioms Miller.square_eq_core
#print axioms Miller.sandwich_nonzero
#print axioms Miller.intrinsic_regular
#print axioms Miller.rightIdeal_core_test
#print axioms Miller.leftIdeal_core_test
#print axioms Miller.CoreEmbedding.transfer
#print axioms Miller.adjoinedEmbedding
#print axioms Miller.existingEmbedding
#print axioms Miller.rMul_assoc
#print axioms Miller.rees_regular
#print axioms Miller.rees_reverseR
#print axioms Miller.rees_reverseL
#print axioms Miller.collapse_mul
#print axioms Miller.coreBiRow
#print axioms Miller.identity_singletons
#print axioms Miller.finite_act_fp
#print axioms Miller.finite_monoid_coherent
#print axioms Miller.birow_coherence
#print axioms Miller.intrinsic_coherence
#print axioms Miller.completely_zero_simple_adjoined_coherent
#print axioms Miller.completely_zero_simple_existing_coherent
#print axioms Miller.rees_matrix_coherent
#print axioms Miller.rees_matrix_existing_coherent
#print axioms Miller.finite_monoid_both
#print axioms Miller.finite_semigroup_adjoined_both
#print axioms Miller.presented_quotient
#print axioms Miller.fp_iff_quotient
#print axioms Miller.fg_iff_finite_set
#print axioms Miller.left_roundtrip
#print axioms Miller.right_roundtrip
