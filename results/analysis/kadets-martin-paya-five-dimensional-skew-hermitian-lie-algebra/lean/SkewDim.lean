import MatrixBracket
import Banach
import Mathlib.Data.Fintype.Prod
namespace KMP
open Matrix
noncomputable section

def SkewSpace (n:ℕ) : Submodule ℝ (Mat n) where
  carrier := {A | Aᵀ = -A}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB
    change (A+B)ᵀ = -(A+B)
    rw [Matrix.transpose_add,hA,hB,neg_add]
  smul_mem' := by
    intro c A hA
    change (c • A)ᵀ = -(c • A)
    rw [Matrix.transpose_smul,hA,smul_neg]

abbrev UpperPair (n:ℕ) := {p:Fin n × Fin n // p.1<p.2}

/-- Upper triangular coefficients determine a real skew matrix, with all
diagonal entries zero. -/
def fill {n:ℕ} (a : UpperPair n→ℝ) : Mat n :=
  fun i j=>if h : i < j then a ⟨(i,j),h⟩ else if h : j < i then -(a ⟨(j,i),h⟩) else 0
lemma fill_skew {n:ℕ} (a:UpperPair n→ℝ) : fill a∈SkewSpace n := by
  change (fill a)ᵀ = -fill a
  ext i j
  change fill a j i = -fill a i j
  rcases lt_trichotomy i j with h|rfl|h
  · simp [fill,h,not_lt_of_gt h]
  · simp [fill]
  · simp [fill,h,not_lt_of_gt h]

def skewEquiv (n:ℕ) : SkewSpace n ≃ₗ[ℝ] (UpperPair n→ℝ) where
  toFun A := fun p=>A.val p.val.1 p.val.2
  invFun a := ⟨fill a,fill_skew a⟩
  left_inv A := by
    apply Subtype.ext
    ext i j
    have h : A.valᵀ = -A.val := A.property
    have he := congrFun (congrFun h i) j
    change A.val j i = - A.val i j at he
    rcases lt_trichotomy i j with h|rfl|h
    · simp [fill,h]
    · have h0 := add_eq_zero_iff_eq_neg.mpr he
      simp [fill]
      linarith
    · simp [fill,h,not_lt_of_gt h,he]
  right_inv a := by
    funext p
    simp [fill,p.property]
  map_add' A B := by funext p; rfl
  map_smul' c A := by funext p; rfl

lemma finrank_skew (n:ℕ) : Module.finrank ℝ (SkewSpace n)=Fintype.card (UpperPair n) := by
  rw [(skewEquiv n).finrank_eq,Module.finrank_pi]

/-- Real Hilbert spaces: KLMM Lemma 3.4(a), with the standard Euclidean
coordinate basis identifying the adjoint with transpose. -/
def HilbertInput : Prop :=
  ∀ n : ℕ, Nonempty (Z (EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] SkewSpace n)

lemma zEuclidean (h:HilbertInput) (n:ℕ) :
    zdim (EuclideanSpace ℝ (Fin n))=Fintype.card (UpperPair n) := by
  obtain ⟨e⟩ := h n
  exact e.finrank_eq.trans (finrank_skew n)
lemma card1 : Fintype.card (UpperPair 1)=0 := by decide +kernel
lemma card2 : Fintype.card (UpperPair 2)=1 := by decide +kernel
lemma card3 : Fintype.card (UpperPair 3)=3 := by decide +kernel
lemma card4 : Fintype.card (UpperPair 4)=6 := by decide +kernel
lemma card5 : Fintype.card (UpperPair 5)=10 := by decide +kernel

end
end KMP
