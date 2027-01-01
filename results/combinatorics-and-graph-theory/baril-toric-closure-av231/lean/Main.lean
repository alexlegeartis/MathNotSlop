import Normalize
import Commuting
open Set
namespace Toric
universe u
noncomputable section

/-- Cut-bit closure theorem, arbitrary universe of WQO label quasiorders.
    The two cyclic coordinates are exactly those in Baril's definition. -/
theorem closure_lwqo {C : Set Perm} (hC : Hereditary C) (h : LWQO.{u} C) :
    Hereditary (Cyclic C) ∧ Hereditary (Lift C) ∧ Hereditary (Torus C) ∧
    LWQO.{u} (Cyclic C) ∧ LWQO.{u} (Lift C) ∧ LWQO.{u} (Torus C) ∧
    Cyclic (Lift C)=Torus C ∧ Lift (Cyclic C)=Torus C :=
  ⟨close_hereditary hC true false,close_hereditary hC false true,
    close_hereditary hC true true,cyclic_lwqo h,lift_lwqo h,torus_lwqo h,
    cyclic_lift_torus C,lift_cyclic_torus C⟩

/-- Exact finite equality-label rates (including p=0). -/
theorem closure_finite_labels (C : Set Perm) (p : ℕ) :
    (EqWQO C (2*p) → EqWQO (Cyclic C) p) ∧
    (EqWQO C (2*p) → EqWQO (Lift C) p) ∧
    (EqWQO C (4*p) → EqWQO (Torus C) p) :=
  ⟨cyclic_finite_labels p,lift_finite_labels p,torus_finite_labels p⟩

/-- All the closures of an lwqo class, and all their hereditary subclasses,
    have finite bases by the independently established two-label theorem. -/
theorem closure_finite_bases (prior : TwoLabelBasisInput) {C : Set Perm}
    (hC : Hereditary C) (h : LWQO.{0} C) :
    FiniteBasis (Cyclic C) ∧ FiniteBasis (Lift C) ∧ FiniteBasis (Torus C) ∧
    (∀ D : Set Perm, Hereditary D → D ⊆ Cyclic C → FiniteBasis D) ∧
    (∀ D : Set Perm, Hereditary D → D ⊆ Lift C → FiniteBasis D) ∧
    (∀ D : Set Perm, Hereditary D → D ⊆ Torus C → FiniteBasis D) :=
  ⟨lwqo_finite_basis prior (close_hereditary hC true false) (cyclic_lwqo h),
    lwqo_finite_basis prior (close_hereditary hC false true) (lift_lwqo h),
    lwqo_finite_basis prior (close_hereditary hC true true) (torus_lwqo h),
    fun _ hD hsub => lwqo_finite_basis prior hD ((cyclic_lwqo h).subset hsub),
    fun _ hD hsub => lwqo_finite_basis prior hD ((lift_lwqo h).subset hsub),
    fun _ hD hsub => lwqo_finite_basis prior hD ((torus_lwqo h).subset hsub)⟩

/-- Baril (2010 manuscript, p.11 Problem 1; Discrete Math. 2011):
    the actual ordinary permutation class tr(Av(231)) is finitely based.
    Here containment is the order-preserving embedding of the normalized
    position and value orders (ordinary permutation pattern containment). -/
theorem baril_problem1 (prior : TwoLabelBasisInput) (sep : SeparableInput) :
    ∃ B : Set Ordinary, B.Finite ∧
      ∀ P : Ordinary, ordinaryModel P∈Torus Av231 ↔
        ∀ Q∈B, ¬Contains (ordinaryModel Q) (ordinaryModel P) := by
  obtain ⟨B,hB,h⟩ := av231_torus_basis prior sep
  refine ⟨normalForm '' B,hB.image _,?_⟩
  intro P
  rw [h]
  constructor
  · intro hp Q hQ hc
    obtain ⟨R,hR,rfl⟩ := hQ
    exact hp R hR (contains_trans (normalize_equiv R).1 hc)
  · intro hp Q hQ hc
    exact hp (normalForm Q) ⟨Q,hQ,rfl⟩ (contains_trans (normalize_equiv Q).2 hc)

/-- Exact effective finite-tree basis method conditional on classical compiler,
    not a numerical execution or guessed basis length. Only the generic
    compiler, the ordinary tree bijection and the two earlier WQO results
    are supplied. Includes the stronger checked height bound and complete
    ordinary output without duplicates. -/
theorem baril_basis_algorithm (prior : TwoLabelBasisInput) (sep : SeparableInput)
    (tree : Tree231Input) (compiler : CompilerInput) :
    (∀ t : Tree Flags, t∈codeList compiler ↔ BasisCode t) ∧
    (∀ t : Tree Flags, (compiler.compile basisF).accepts t →
      t.height+1≤(compiler.compile basisF).states) ∧
    (ordinaryBasis compiler).Nodup ∧
    (∀ Q∈ordinaryBasis compiler, Minimal (Torus Av231) (ordinaryModel Q)) ∧
    (∀ P : Ordinary, Minimal (Torus Av231) (ordinaryModel P) → P∈ordinaryBasis compiler) ∧
    ∀ P : Ordinary, ordinaryModel P∈Torus Av231 ↔
      ∀ Q∈ordinaryBasis compiler, ¬Contains (ordinaryModel Q) (ordinaryModel P) := by
  refine ⟨codeList_exact prior sep compiler,?_,ordinary_basis_exact prior sep tree compiler⟩
  intro t ht
  obtain ⟨k,hk⟩ := encoding_bounded prior sep
  exact accepted_height_bound _ k (fun t ha => hk t ((compile_basis compiler t).1 ha)) ht

end
end Toric

#print axioms Toric.closure_lwqo
#print axioms Toric.closure_finite_labels
#print axioms Toric.closure_finite_bases
#print axioms Toric.baril_problem1
#print axioms Toric.baril_basis_algorithm
#print axioms Toric.complete_encoding
#print axioms Toric.eval_basisF
#print axioms Toric.accepted_height_bound
#print axioms Toric.computeBasis_exact
#print axioms Toric.ordinary_basis_exact
#print axioms Toric.equivalent_normal_iff
