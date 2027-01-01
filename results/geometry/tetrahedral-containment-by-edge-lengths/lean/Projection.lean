module
public import PolynomialBase
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Degree
@[expose] public section
open scoped Matrix BigOperators
open Matrix Polynomial Finset
namespace TetraGeom

/-- Sylvester columns, ordered by ascending degree. Reordering/reversing
rows and columns from the descending-row convention only changes sign. -/
noncomputable def sylv (p q : BP) (m n : ℕ) :
    Matrix (Fin (m+n)) (Fin (m+n)) RP := fun i j=>
  if j.val < n then if j.val ≤ i.val then p.coeff (i.val-j.val) else 0
    else if j.val-n ≤ i.val then q.coeff (i.val-(j.val-n)) else 0
noncomputable def res (p q : BP) : RP := (sylv p q p.natDegree q.natDegree).det

/-- Degree estimate adapted from VI-1032/Projection.lean. -/
theorem projection_degree {m n : ℕ} (hm : m ≤ 2) (hn : n ≤ 2)
    (M : Matrix (Fin (m+n)) (Fin (m+n)) RP)
    (h : ∀ i j, (M i j).natDegree ≤ 2) : M.det.natDegree ≤ 8 := by
  classical
  rw [Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (m+n), (2:ℕ) := Finset.sum_le_sum (fun i _ => h (σ i) i)
    _ = (m+n)*2 := by simp
    _ ≤ 8 := by omega

theorem res_degree {p q : BP} (hp : BidegTwo p) (hq : BidegTwo q) :
    (res p q).natDegree≤8 := by
  unfold res
  apply projection_degree hp.1 hq.1
  intro i j
  unfold sylv
  split_ifs <;> simp [hp.2,hq.2]

theorem derivative_bideg {p : BP} (h : BidegTwo p) : BidegTwo p.derivative := by
  constructor
  · have hh := natDegree_derivative_le p
    exact hh.trans ((Nat.sub_le _ _).trans h.1)
  · intro j
    rw [coeff_derivative]
    exact natDegree_mul_le.trans (by rw [←Nat.cast_succ,natDegree_natCast,add_zero]; exact h.2 (j+1))

theorem leading_degree {p : BP} (h : BidegTwo p) : p.leadingCoeff.natDegree≤2 :=
  h.2 p.natDegree

/-- Standard factor basis of a finite bivariate polynomial family. The
content may be zero for identically zero input. Factor multiplicities
are natural numbers. The pairwise and derivative resultants are nonzero. -/
structure FactorBasis {ι : Type} [Fintype ι] (p : ι→BP) where
  size : ℕ
  factor : Fin size→BP
  content : ι→RP
  multiplicity : ι→Fin size→ℕ
  factorization : ∀ j,p j=Polynomial.C (content j)*∏ i,factor i^(multiplicity j i)
  pos_degree : ∀ i,0<(factor i).natDegree
  factor_bideg : ∀ i,BidegTwo (factor i)
  content_deg : ∀ j,(content j).natDegree≤2
  squarefree : ∀ i,res (factor i) (factor i).derivative≠0
  coprime : ∀ i j,i≠j → res (factor i) (factor j)≠0

/-- Classical squarefree-basis decomposition (Gauss lemma / UFD of
R[x,y], characteristic zero and Sylvester resultant theorem).
Explicit external theorem, not an axiom or a tetrahedron premise. -/
def FactorBasisExists : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : ι→BP), (∀ j,BidegTwo (p j))→Nonempty (FactorBasis p)

noncomputable def projection {ι : Type} [Fintype ι] {p : ι→BP} (B : FactorBasis p) : Finset RP := by
  classical
  exact ((Finset.univ.image B.content) ∪
    (Finset.univ.image (fun i=> (B.factor i).leadingCoeff)) ∪
    (Finset.univ.image (fun i=>res (B.factor i) (B.factor i).derivative)) ∪
    ((Finset.univ : Finset (Fin B.size × Fin B.size)).filter (fun ij=>ij.1≠ij.2)).image
      (fun ij=>res (B.factor ij.1) (B.factor ij.2))).filter (·≠0)

theorem projection_nonzero {ι : Type} [Fintype ι] {p : ι→BP} (B : FactorBasis p)
    {r : RP} (hr : r∈projection B) : r≠0 := (Finset.mem_filter.mp hr).2

theorem projection_deg {ι : Type} [Fintype ι] {p : ι→BP} (B : FactorBasis p) {r : RP}
    (hr : r∈projection B) : r.natDegree≤8 := by
  classical
  unfold projection at hr
  simp only [Finset.mem_filter,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at hr
  rcases hr.1 with ((⟨j,rfl⟩|⟨i,rfl⟩)|⟨i,rfl⟩)|⟨ij,_,rfl⟩
  · exact (B.content_deg j).trans (by decide)
  · exact (leading_degree (B.factor_bideg i)).trans (by decide)
  · exact res_degree (B.factor_bideg i) (derivative_bideg (B.factor_bideg i))
  · exact res_degree (B.factor_bideg ij.1) (B.factor_bideg ij.2)

theorem content_mem {ι : Type} [Fintype ι] {p : ι→BP} (B : FactorBasis p) (j : ι)
    (h : B.content j≠0) : B.content j∈projection B := by
  classical
  simp [projection,h,Finset.mem_image]
theorem leading_mem {ι : Type} [Fintype ι] {p : ι→BP} (B : FactorBasis p) (i : Fin B.size) :
    (B.factor i).leadingCoeff∈projection B := by
  classical
  have hn : (B.factor i)≠0 := by intro h; simpa [h] using B.pos_degree i
  simp [projection,leadingCoeff_ne_zero.mpr hn,Finset.mem_image]
theorem squarefree_mem {ι : Type} [Fintype ι] {p : ι→BP} (B : FactorBasis p) (i : Fin B.size) :
    res (B.factor i) (B.factor i).derivative∈projection B := by
  classical
  simp [projection,B.squarefree i,Finset.mem_image]
theorem coprime_mem {ι : Type} [Fintype ι] {p : ι→BP} (B : FactorBasis p)
    (i j : Fin B.size) (hij : i≠j) : res (B.factor i) (B.factor j)∈projection B := by
  classical
  simp only [projection,Finset.mem_filter,Finset.mem_union,Finset.mem_image,
    Finset.mem_univ,true_and,ne_eq]
  exact ⟨Or.inr ⟨(i,j),hij,rfl⟩,B.coprime i j hij⟩

#print axioms TetraGeom.projection_degree
#print axioms TetraGeom.projection_deg
end TetraGeom
