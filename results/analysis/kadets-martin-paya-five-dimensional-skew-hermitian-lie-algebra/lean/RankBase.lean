import MatrixBracket
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Basic
namespace KMP
open Matrix
noncomputable section

/-- Fixed elementary rotation matrices on mutually orthogonal coordinate
planes. An unpaired last coordinate, if any, is fixed. -/
def rotUnit (n:ℕ) (k:Fin (n/2)) : Mat n :=
  fun i j=>if i.val=2*k.val ∧ j.val=2*k.val+1 then 1
    else if j.val=2*k.val ∧ i.val=2*k.val+1 then -1 else 0
def rotSub (n:ℕ) : Submodule ℝ (Mat n) :=
  Submodule.span ℝ (Set.range (rotUnit n))

/-- The classical simultaneous orthogonal real normal form, specialized to a
finite commuting family of real skew matrices; zero two-dimensional blocks are
allowed. E.g. Kushel, arXiv:1910.10372v1, Thm 7 and forms (5),(7). -/
def RotationInput : Prop :=
  ∀ (n k:ℕ) (A:Fin k→Mat n),
    (∀ i, (A i)ᵀ = -A i) → (∀ i j, A i * A j = A j * A i) →
    ∃ Q:Mat n, Q*Qᵀ=1 ∧ Qᵀ*Q=1 ∧ ∀ i, Qᵀ*A i*Q∈rotSub n

def conjugateLin {n:ℕ} (Q:Mat n) : Mat n →ₗ[ℝ] Mat n where
  toFun A:= Qᵀ*A*Q
  map_add' A B:=by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' c A:=by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

lemma conjugate_inj {n:ℕ} (Q:Mat n) (hQ:Q*Qᵀ=1) :
    Function.Injective (conjugateLin Q) := by
  intro A B he
  change Qᵀ*A*Q=Qᵀ*B*Q at he
  have H := congrArg (fun V:Mat n=>Q*V*Qᵀ) he
  have hcancel (X:Mat n) : Q*(Qᵀ*X*Q)*Qᵀ=X := by
    calc
      Q*(Qᵀ*X*Q)*Qᵀ = (Q*Qᵀ)*X*(Q*Qᵀ) := by noncomm_ring
      _ = X := by rw [hQ,one_mul,mul_one]
  simpa only [hcancel] using H

lemma rot_rank (n:ℕ) : Module.finrank ℝ (rotSub n) ≤ n/2 := by
  classical
  unfold rotSub
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact (Fintype.card_range_le (rotUnit n)).trans_eq (Fintype.card_fin _)

theorem commuting_rank (h:RotationInput) {n k:ℕ} (A:Fin k→Mat n)
    (hs:∀ i, (A i)ᵀ = -A i) (hc:∀ i j, A i*A j=A j*A i)
    (hi:LinearIndependent ℝ A) : k≤n/2 := by
  obtain ⟨Q,hQ,hQ',hm⟩ := h n k A hs hc
  have li := hi.map' (conjugateLin Q) (LinearMap.ker_eq_bot.mpr (conjugate_inj Q hQ))
  let v : Fin k → rotSub n := fun i=>⟨conjugateLin Q (A i),hm i⟩
  have hv : LinearIndependent ℝ v := LinearIndependent.of_comp (rotSub n).subtype li
  exact (Fintype.card_fin k ▸ hv.fintype_card_le_finrank).trans (rot_rank n)
end
end KMP
