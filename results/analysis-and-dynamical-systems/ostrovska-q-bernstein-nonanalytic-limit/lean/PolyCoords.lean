import CoeffUniform
import Mathlib.Topology.ContinuousMap.Weierstrass
open Filter Set Finset Polynomial
open scoped Topology BigOperators Polynomial
noncomputable section
namespace QB

def coord (q : ℝ) (n k : ℕ) (P : ℝ[X]) : ℝ := ∑ m ∈ range (P.natDegree+1), P.coeff m * cm q n k m

theorem coord_identity (U : PartitionUnity) {q : ℝ} (hq : 1<q) {n : ℕ} (P : ℝ[X])
    (hP : P.natDegree≤n) (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    ∑ k ∈ range (n+1), coord q n k P*basis q n k x=P.eval x := by
  unfold coord
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [←mul_sum]
  rw [P.eval_eq_sum_range]
  apply sum_congr rfl
  intro m hm
  rw [mono_identity U hq (by have := mem_range.mp hm; omega) x hx]

theorem coord_low {q : ℝ} {M n k : ℕ} (hk : k≤M) {P : ℝ[X]}
    (hP : ∀ i≤M, P.coeff i=0) : coord q n k P=0 := by
  apply sum_eq_zero
  intro m hm
  by_cases h : m≤M
  · rw [hP m h,zero_mul]
  · rw [cm_lt_index (show k<m by omega),mul_zero]

theorem coord_diag {q : ℝ} (hq : 1<q) {n : ℕ} {P : ℝ[X]} (hP : P.natDegree≤n) :
    coord q n n P=P.eval 1 := by
  unfold coord; rw [P.eval_eq_sum_range]
  apply sum_congr rfl; intro m hm
  have hm' := mem_range.mp hm
  rw [cm_diag hq (show m≤n by omega),one_pow]

theorem sum_coord_uniform {q : ℝ} (hq : 1<q) (c : ℕ→ℝ) (s : Finset ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ N, ∀ n≥N, ∀ k≤n, |(∑ m∈s,c m*cm q n k m) - ∑ m∈s,c m*node q n k^m| < ε := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty => exact ⟨0,fun n hn k hk => by simp [hε]⟩
  | @insert a s ha ih =>
    obtain ⟨N,hN⟩ := ih (show 0<ε/2 by linarith)
    have hp : 0<2*(|c a|+1) := by positivity
    obtain ⟨L,hL⟩ := mono_uniform hq a (div_pos hε hp)
    refine ⟨max N L,fun n hn k hk => ?_⟩
    rw [sum_insert ha,sum_insert ha]
    have H1 := hN n (by omega) k hk
    have H2 := hL n (by omega) k hk
    have H3 := (lt_div_iff₀ hp).1 H2
    have H4 : |c a*cm q n k a-c a*node q n k^a| < ε/2 := by
      rw [←mul_sub,abs_mul]
      nlinarith [abs_nonneg (cm q n k a-node q n k^a)]
    have H5 : c a * cm q n k a + (∑ m∈s,c m*cm q n k m) -
        (c a*node q n k^a+∑ m∈s,c m*node q n k^m) =
        (c a*cm q n k a-c a*node q n k^a)+((∑ m∈s,c m*cm q n k m)-∑ m∈s,c m*node q n k^m) := by ring
    rw [H5]
    exact lt_of_le_of_lt (abs_add_le ..) (by linarith)

theorem coord_uniform {q : ℝ} (hq : 1<q) (P : ℝ[X]) {ε : ℝ} (hε : 0<ε) :
    ∃ N, ∀ n≥N, ∀ k≤n, |coord q n k P-P.eval (node q n k)| < ε := by
  simp_rw [coord,Polynomial.eval_eq_sum_range]
  exact sum_coord_uniform hq P.coeff _ hε

end QB
