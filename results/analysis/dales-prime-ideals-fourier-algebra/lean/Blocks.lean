import Growth
import Disjoint
open Set Filter Topology
namespace Dales
noncomputable section
open scoped Classical
variable {Γ B : Type*} [AddCommGroup Γ] [Infinite Γ]
    [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
variable (D : Data Γ B) (W : Windows D)
structure Blocks where
  N : ℕ→ℕ
  center : ℕ→Γ
  separate : ∀ i j : ℕ, i<j → ∀ x∈W.support (N i), ∀ y∈W.support (N j),
    center i+x ≠ center j+y

variable {D W}
def onBlock (Q : Blocks D W) (j : ℕ) (γ : Γ) : Prop :=
  γ-Q.center j ∈ W.support (Q.N j)
theorem block_ne (Q : Blocks D W) {i j : ℕ} (hij : i≠j) {γ : Γ}
    (hi : onBlock Q i γ) (hj : onBlock Q j γ) : False := by
  rcases lt_or_gt_of_ne hij with h|h
  · have H := Q.separate i j h _ hi _ hj
    exact H (by abel)
  · have H := Q.separate j i h _ hj _ hi
    exact H (by abel)
def unionBlocks (Q : Blocks D W) : Set Γ := {γ | ∃ j, onBlock Q j γ}
def bump (Q : Blocks D W) (j : ℕ) : B := D.shift (Q.center j) (W.w (Q.N j))
def bumpA (Q : Blocks D W) (u : B) (j : ℕ) : B :=
    D.shift (Q.center j) (W.w (Q.N j)*u)
def bTerm (Q : Blocks D W) (j : ℕ) : B := (epsilon j:ℂ) • bump Q j
def aTerm (Q : Blocks D W) (u : B) (j : ℕ) : B := (epsilon j:ℂ) • bumpA Q u j
theorem bTerm_mem (Q : Blocks D W) (j : ℕ) : bTerm Q j∈D.A := by
  unfold bTerm bump
  rw [Algebra.smul_def]
  exact D.A.mul_mem_left _ (D.shift_mem _ _ (W.mem_A _))
theorem aTerm_mem (Q : Blocks D W) (u : B) (j : ℕ) : aTerm Q u j∈D.A := by
  unfold aTerm bumpA
  rw [Algebra.smul_def]
  exact D.A.mul_mem_left _ (D.shift_mem _ _ (D.A.mul_mem_right _ (W.mem_A _)))
theorem b_sum (Q : Blocks D W) : Summable (bTerm Q) := eps_sum.of_norm_bounded fun j => by
  unfold bTerm bump
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (eps_pos j),D.shift_norm]
  exact mul_le_of_le_one_right (eps_pos j).le (W.unit_norm _)
theorem a_sum (Q : Blocks D W) (u : B) : Summable (aTerm Q u) := (eps_sum.mul_right ‖u‖).of_norm_bounded fun j => by
  unfold aTerm bumpA
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (eps_pos j),D.shift_norm]
  calc
    epsilon j * ‖W.w (Q.N j)*u‖ ≤ epsilon j * (‖W.w (Q.N j)‖*‖u‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) (eps_pos j).le
    _ ≤ epsilon j * ‖u‖ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg u) (W.unit_norm (Q.N j))) (eps_pos j).le

def bZero (Q : Blocks D W) : B := ∑' j, bTerm Q j
def aZero (Q : Blocks D W) (u : B) : B := ∑' j, aTerm Q u j
theorem bZero_mem (Q : Blocks D W) : bZero Q∈D.A :=
    tsum_mem D (b_sum Q) (bTerm_mem Q)
theorem aZero_mem (Q : Blocks D W) (u : B) : aZero Q u∈D.A :=
    tsum_mem D (a_sum Q u) (aTerm_mem Q u)

theorem bump_ev (Q : Blocks D W) (j : ℕ) (γ : Γ) :
    D.ev (bump Q j) γ = D.ev (W.w (Q.N j)) (γ-Q.center j) := D.shift_ev _ _ _
theorem bumpA_ev (Q : Blocks D W) (u : B) (j : ℕ) (γ : Γ) :
    D.ev (bumpA Q u j) γ = D.ev (W.w (Q.N j)) (γ-Q.center j)*D.ev u (γ-Q.center j) := by
  rw [bumpA,D.shift_ev,ev_mul]
theorem bTerm_ev (Q : Blocks D W) (j : ℕ) (γ : Γ) :
    D.ev (bTerm Q j) γ = (epsilon j:ℂ)*D.ev (W.w (Q.N j)) (γ-Q.center j) := by
  rw [bTerm,ev_smul,bump_ev]
theorem aTerm_ev (Q : Blocks D W) (u : B) (j : ℕ) (γ : Γ) :
    D.ev (aTerm Q u j) γ = (epsilon j:ℂ)*(D.ev (W.w (Q.N j)) (γ-Q.center j)*D.ev u (γ-Q.center j)) := by
  rw [aTerm,ev_smul,bumpA_ev]
theorem block_off (Q : Blocks D W) (j : ℕ) (γ : Γ) (h : ¬onBlock Q j γ) :
    D.ev (W.w (Q.N j)) (γ-Q.center j)=0 := by
  by_contra hn
  exact h ((W.exact_support _ _).mpr hn)
theorem bZero_on (Q : Blocks D W) (j : ℕ) (γ : Γ) (h : onBlock Q j γ) :
    D.ev (bZero Q) γ = D.ev (bTerm Q j) γ := by
  rw [bZero,ev_tsum D (b_sum Q)]
  apply tsum_eq_single j
  intro i hi
  rw [bTerm_ev,block_off Q i γ (fun hh => block_ne Q hi hh h),mul_zero]
theorem aZero_on (Q : Blocks D W) (u : B) (j : ℕ) (γ : Γ) (h : onBlock Q j γ) :
    D.ev (aZero Q u) γ = D.ev (aTerm Q u j) γ := by
  rw [aZero,ev_tsum D (a_sum Q u)]
  apply tsum_eq_single j
  intro i hi
  rw [aTerm_ev,block_off Q i γ (fun hh => block_ne Q hi hh h),zero_mul,mul_zero]
theorem bZero_off (Q : Blocks D W) (γ : Γ) (h : γ∉unionBlocks Q) : D.ev (bZero Q) γ=0 := by
  rw [bZero,ev_tsum D (b_sum Q)]
  have H (j : ℕ) : D.ev (bTerm Q j) γ=0 := by
    rw [bTerm_ev,block_off Q j γ (fun hh => h ⟨j,hh⟩),mul_zero]
  simp [H]
theorem aZero_off (Q : Blocks D W) (u : B) (γ : Γ) (h : γ∉unionBlocks Q) : D.ev (aZero Q u) γ=0 := by
  rw [aZero,ev_tsum D (a_sum Q u)]
  have H (j : ℕ) : D.ev (aTerm Q u j) γ=0 := by
    rw [aTerm_ev,block_off Q j γ (fun hh => h ⟨j,hh⟩),zero_mul,mul_zero]
  simp [H]
end
end Dales
