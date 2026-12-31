import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Matrix BigOperators
namespace ACH
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual sum of absolute eigenvalues of a real symmetric matrix,
not an abstract norm with desired inequalities assumed. -/
def energy (A : Matrix ι ι ℝ) (hA : A.IsHermitian) : ℝ :=
  ∑ i, |hA.eigenvalues i|

def Orthogonal (Q : Matrix ι ι ℝ) : Prop :=
  Qᵀ*Q=1 ∧ Q*Qᵀ=1

theorem orthogonal_transpose {Q : Matrix ι ι ℝ} (h : Orthogonal Q) :
    Orthogonal Qᵀ := by simpa [Orthogonal, and_comm] using h

theorem orthogonal_mul {Q R : Matrix ι ι ℝ} (hQ : Orthogonal Q) (hR : Orthogonal R) :
    Orthogonal (Q*R) := by
  constructor
  · rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Qᵀ,
      hQ.1,Matrix.one_mul,hR.1]
  · rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc R,hR.2,
      Matrix.one_mul,hQ.2]

theorem diagonal_orthogonal (s : ι→ℝ) (hs : ∀ i,s i*s i=1) :
    Orthogonal (Matrix.diagonal s) := by
  constructor <;> rw [Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal] <;>
    ext i j <;> by_cases he : i=j <;> simp [Matrix.one_apply,he,hs]

def pair (Q A : Matrix ι ι ℝ) : ℝ := Matrix.trace (Qᵀ*A)

theorem pair_eq_sum (Q A : Matrix ι ι ℝ) :
    pair Q A=∑ i,∑ j,Q i j*A i j := by
  unfold pair Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply,Matrix.transpose_apply]
  rw [Finset.sum_comm]

theorem pair_add (Q A B : Matrix ι ι ℝ) :
    pair Q (A+B)=pair Q A+pair Q B := by
  simp [pair,Matrix.mul_add]

/-- Quadratic-form contraction (symmetric part of a trace-norm test).
This class contains every real orthogonal matrix. It is also closed
under taking restrictions and disjoint block sums. -/
def Test (Q : Matrix ι ι ℝ) : Prop :=
  ∀ v : ι→ℝ, |v ⬝ᵥ (Q *ᵥ v)|≤∑ i,v i^2

theorem dot_self_eq_sq (v : ι→ℝ) : v ⬝ᵥ v=∑ i,v i^2 := by simp [dotProduct,pow_two]

theorem orthogonal_norm_sq {Q : Matrix ι ι ℝ} (hQ : Orthogonal Q) (v : ι→ℝ) :
    ∑ i,(Q*ᵥ v) i^2=∑ i,v i^2 := by
  rw [← dot_self_eq_sq,← dot_self_eq_sq]
  calc
    (Q*ᵥ v) ⬝ᵥ (Q*ᵥ v) = (v ᵥ* Qᵀ) ⬝ᵥ (Q*ᵥ v) := by rw [Matrix.vecMul_transpose]
    _ = ((v ᵥ* Qᵀ) ᵥ* Q) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
    _ = v ⬝ᵥ v := by rw [Matrix.vecMul_vecMul,hQ.1,Matrix.vecMul_one]

theorem orthogonal_test {Q : Matrix ι ι ℝ} (hQ : Orthogonal Q) : Test Q := by
  intro v
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (Q*ᵥ v)
  rw [orthogonal_norm_sq hQ] at hc
  change (v ⬝ᵥ (Q*ᵥ v))^2≤(∑ i,v i^2)*(∑ i,v i^2) at hc
  have hnon : 0≤∑ i,v i^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [← sq_abs] at hc
  nlinarith [abs_nonneg (v ⬝ᵥ (Q*ᵥ v))]

/-- Use Mathlib's actual real-Hermitian spectral theorem. -/
theorem spectral_decomp (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    ∃ U : Matrix ι ι ℝ, Orthogonal U ∧
      A=U*Matrix.diagonal hA.eigenvalues*Uᵀ := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  have h1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have h2 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hu : Orthogonal U := by
    constructor
    · simpa only [U,Unitary.coe_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using h1
    · simpa only [U,Unitary.coe_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using h2
  refine ⟨U,hu,?_⟩
  have h := hA.spectral_theorem
  simpa only [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id,
    Function.id_comp,U] using h

theorem pair_diagonal (Q : Matrix ι ι ℝ) (d : ι→ℝ) :
    pair Q (Matrix.diagonal d)=∑ i,Q i i*d i := by
  rw [pair_eq_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [Matrix.diagonal_apply,Ne.symm hji]
  · simp

theorem pair_conjugate (Q U A : Matrix ι ι ℝ) :
    pair Q (U*A*Uᵀ)=pair (Uᵀ*Q*U) A := by
  unfold pair
  rw [Matrix.transpose_mul, Matrix.transpose_mul,Matrix.transpose_transpose]
  rw [← Matrix.mul_assoc Qᵀ,Matrix.trace_mul_comm,Matrix.mul_assoc Uᵀ]
  simp only [Matrix.mul_assoc]

theorem orthogonal_column_sq {U : Matrix ι ι ℝ} (hU : Orthogonal U) (i : ι) :
    ∑ j,U j i^2=1 := by
  have h := congrArg (fun M : Matrix ι ι ℝ => M i i) hU.1
  simpa [Matrix.mul_apply,pow_two] using h

theorem conjugate_diag_abs_le {Q U : Matrix ι ι ℝ}
    (hQ : Test Q) (hU : Orthogonal U) (i : ι) :
    |(Uᵀ*Q*U) i i|≤1 := by
  have h := hQ (fun j => U j i)
  rw [orthogonal_column_sq hU] at h
  have he : (Uᵀ*Q*U) i i=(fun j => U j i) ⬝ᵥ (Q*ᵥ (fun j => U j i)) := by
    rw [Matrix.mul_assoc]
    simp [Matrix.mul_apply,Matrix.mulVec,dotProduct]
  rwa [he]

/-- Trace test bound for the actual energy, proved by spectral
decomposition and the quadratic bound on each eigenvector. -/
theorem pair_le_energy (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (Q : Matrix ι ι ℝ) (hQ : Test Q) :
    pair Q A≤energy A hA := by
  obtain ⟨U,hU,he⟩ := spectral_decomp A hA
  calc
    pair Q A = pair (Uᵀ*Q*U) (Matrix.diagonal hA.eigenvalues) := by
      conv_lhs => rw [he,pair_conjugate]
    _ = ∑ i,(Uᵀ*Q*U) i i*hA.eigenvalues i := pair_diagonal _ _
    _ ≤ ∑ i,|hA.eigenvalues i| := by
      apply Finset.sum_le_sum
      intro i hi
      have hh := conjugate_diag_abs_le hQ hU i
      calc
        _ ≤ |(Uᵀ*Q*U) i i*hA.eigenvalues i| := le_abs_self _
        _ = |(Uᵀ*Q*U) i i| * |hA.eigenvalues i| := abs_mul _ _
        _ ≤ 1*|hA.eigenvalues i| := mul_le_mul_of_nonneg_right hh (abs_nonneg _)
        _ = _ := one_mul _

def signed (x : ℝ) : ℝ := if 0≤x then 1 else -1

theorem signed_sq (x : ℝ) : signed x*signed x=1 := by unfold signed; split_ifs <;> norm_num

theorem signed_mul (x : ℝ) : signed x*x=|x| := by
  unfold signed; split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (lt_of_not_ge h)]

/-- The eigenbasis sign test attains the true energy. -/
theorem energy_attained (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    ∃ Q : Matrix ι ι ℝ, Orthogonal Q ∧ pair Q A=energy A hA := by
  obtain ⟨U,hU,he⟩ := spectral_decomp A hA
  let D := Matrix.diagonal (fun i => signed (hA.eigenvalues i))
  have hd : Orthogonal D := diagonal_orthogonal _ (fun i => signed_sq _)
  let Q := U*D*Uᵀ
  refine ⟨Q,orthogonal_mul (orthogonal_mul hU hd) (orthogonal_transpose hU),?_⟩
  have hdiag : Uᵀ*Q*U=D := by
    unfold Q
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ, hU.1,Matrix.one_mul,
      Matrix.mul_assoc D,hU.1,Matrix.mul_one]
  calc
    pair Q A = pair (Uᵀ*Q*U) (Matrix.diagonal hA.eigenvalues) := by
      conv_lhs => rw [he,pair_conjugate]
    _ = pair D (Matrix.diagonal hA.eigenvalues) := by rw [hdiag]
    _ = energy A hA := by rw [pair_diagonal]; simp [D,energy,signed_mul]

/-- In particular, energy is the maximum trace pairing over Test Q;
all universal upper and constructive lower bounds are now rigorous. -/
theorem energy_le_of_tests (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (b : ℝ)
    (h : ∀ Q : Matrix ι ι ℝ, Test Q → pair Q A≤b) : energy A hA≤b := by
  obtain ⟨Q,hQ,he⟩ := energy_attained A hA
  rw [← he]
  exact h Q (orthogonal_test hQ)

theorem energy_triangle (A B : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hAB : (A+B).IsHermitian) :
    energy (A+B) hAB≤energy A hA+energy B hB := by
  apply energy_le_of_tests
  intro Q hQ
  rw [pair_add]
  exact add_le_add (pair_le_energy A hA Q hQ) (pair_le_energy B hB Q hQ)

/-- An actual orthogonal test yields the advertised lower bound. -/
theorem ortho_pair_le_energy (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (Q : Matrix ι ι ℝ) (hQ : Orthogonal Q) :
    pair Q A≤energy A hA := pair_le_energy A hA Q (orthogonal_test hQ)

#print axioms spectral_decomp
#print axioms pair_le_energy
#print axioms energy_attained
#print axioms energy_triangle
end
end ACH
