import Converse
import Mathlib.Analysis.InnerProductSpace.l2Space

noncomputable section
namespace JTZ
open Set Filter Metric
open scoped Topology RealInnerProductSpace NNReal ENNReal lp

/-- Literal real square-summable sequences; zero-based coordinate n in Lean
corresponds to positive basis index n+1 in the note. -/
abbrev L2 := ℓ²(ℕ,ℝ)

def coeff (n : ℕ) : ℝ := 1-1/((n:ℝ)+2)

theorem coeff_bounds (n : ℕ) : (1/2:ℝ)≤coeff n ∧ coeff n<1 := by
  have hn : (0:ℝ)≤n := Nat.cast_nonneg _
  have hp : (0:ℝ)<(n:ℝ)+2 := by linarith
  have h1 : 1/((n:ℝ)+2)≤(1/2:ℝ) := (div_le_iff₀ hp).2 (by linarith)
  have h2 := one_div_pos.mpr hp
  unfold coeff
  constructor <;> linarith

theorem coeff_pos (n : ℕ) : 0<coeff n := lt_of_lt_of_le (by norm_num) (coeff_bounds n).1

theorem coeff_tends : Tendsto coeff atTop (𝓝 1) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp
    (show Tendsto (fun n : ℕ=>n+1) atTop atTop from (strictMono_nat_of_lt_succ fun n=>by omega).tendsto_atTop)
  have H : Tendsto (fun n : ℕ=>1/((n:ℝ)+2)) atTop (𝓝 0) := by
    refine h.congr ?_
    intro n
    simp only [Function.comp_apply,Nat.cast_succ]
    ring
  change Tendsto (fun n : ℕ=>1-1/((n:ℝ)+2)) atTop (𝓝 1)
  simpa using ((show Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds).sub H)

theorem coeff_mul_norm_le (x : L2) (n : ℕ) : ‖coeff n*x n‖≤‖x n‖ := by
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (coeff_pos n)]
  exact mul_le_of_le_one_left (norm_nonneg _) (coeff_bounds n).2.le

def diagMap (x : L2) : L2 :=
  ⟨fun n=>coeff n*x n,(lp.memℓp x).mono' (coeff_mul_norm_le x)⟩

@[simp] theorem diagMap_apply (x : L2) (n : ℕ) : diagMap x n=coeff n*x n := rfl

theorem diagMap_norm_le (x : L2) : ‖diagMap x‖≤‖x‖ :=
  lp.norm_mono (by norm_num : (2:ℝ≥0∞)≠0) (coeff_mul_norm_le x)

def diagLinear : L2→ₗ[ℝ]L2 where
  toFun := diagMap
  map_add' x y := by
    apply lp.ext
    funext n
    simp only [diagMap_apply,lp.coeFn_add,Pi.add_apply,mul_add]
  map_smul' r x := by
    apply lp.ext
    funext n
    simp only [diagMap_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

def diagA : L2→L[ℝ]L2 :=
  diagLinear.mkContinuous 1 (fun x=>by simpa [diagLinear] using diagMap_norm_le x)

@[simp] theorem diagA_apply (x : L2) (n : ℕ) : diagA x n=coeff n*x n := rfl

theorem diagA_symm : diagA.IsSymmetric := by
  intro x y
  change ⟪diagA x,y⟫=⟪x,diagA y⟫
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  congr 1
  funext n
  simp [Real.inner_apply]
  ring

theorem l2_square_summable (x : L2) : Summable (fun n=> (x n)^2) := by
  simpa [Real.inner_apply,pow_two] using (lp.summable_inner (𝕜:=ℝ) x x)

theorem l2_q (x : L2) : q x=∑' n, (x n)^2 := by
  rw [q,←real_inner_self_eq_norm_sq,lp.inner_eq_tsum]
  simp [Real.inner_apply,pow_two]

theorem diag_quad (x : L2) : quad diagA x=∑' n, coeff n*(x n)^2 := by
  rw [quad,lp.inner_eq_tsum]
  congr 1
  funext n
  simp [Real.inner_apply,pow_two]
  ring

theorem diag_quad_summable (x : L2) : Summable (fun n=>coeff n*(x n)^2) := by
  simpa [diagA_apply,Real.inner_apply,pow_two,mul_assoc,mul_comm,mul_left_comm] using
    (lp.summable_inner (𝕜:=ℝ) (diagA x) x)

theorem diag_quad_lower (x : L2) : (1/2:ℝ)*q x≤quad diagA x := by
  rw [l2_q,diag_quad,←tsum_mul_left]
  exact ((l2_square_summable x).mul_left (1/2:ℝ)).tsum_le_tsum
    (fun n=>mul_le_mul_of_nonneg_right (coeff_bounds n).1 (sq_nonneg _))
    (diag_quad_summable x)

theorem diag_quad_upper (x : L2) : quad diagA x≤q x := by
  rw [diag_quad,l2_q]
  exact (diag_quad_summable x).tsum_le_tsum
    (fun n=>mul_le_of_le_one_left (sq_nonneg _) (coeff_bounds n).2.le)
    (l2_square_summable x)

def basisVec (n : ℕ) : L2 := lp.single 2 n (1:ℝ)

theorem basis_norm (n : ℕ) : ‖basisVec n‖=1 := by
  simpa [basisVec] using lp.norm_single (by norm_num : (0:ℝ≥0∞)<2) n (1:ℝ)

theorem diag_basis (n : ℕ) : diagA (basisVec n)=coeff n • basisVec n := by
  apply lp.ext
  funext k
  simp only [diagA_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases hk : k=n
  · subst k
    simp
  · have H : basisVec n k=0 := lp.single_apply_ne 2 n 1 hk
    simp [H]

theorem diag_norm : ‖diagA‖=1 := by
  apply le_antisymm
  · exact diagA.opNorm_le_bound (by norm_num) (fun x=>by change ‖diagMap x‖≤1*‖x‖; simpa using diagMap_norm_le x)
  · apply le_of_tendsto' coeff_tends
    intro n
    have H := diagA.le_opNorm (basisVec n)
    rw [diag_basis,norm_smul,basis_norm,Real.norm_eq_abs,abs_of_pos (coeff_pos n),mul_one,mul_one] at H
    exact H

theorem diag_no_top (x : L2) (h : diagA x=(1:ℝ) • x) : x=0 := by
  apply lp.ext
  funext n
  have H := congrArg (fun y : L2=>y n) h
  simp [diagA_apply] at H
  have hn : coeff n-1≠0 := by have := (coeff_bounds n).2; linarith
  have hprod : (coeff n-1)*x n=0 := by linarith
  rcases mul_eq_zero.mp hprod with hh|hh
  · exact False.elim (hn hh)
  · simpa using hh

def diagonal : Data L2 where
  A := diagA
  c := 1/2
  M := 1
  cpos := by norm_num
  Mpos := by norm_num
  top_norm := diag_norm.symm
  symm := diagA_symm
  lower := diag_quad_lower
  upper := fun x=>by simpa using diag_quad_upper x

theorem diagonal_no_eigen : diagonal.NoTopEigen := diag_no_top

theorem diag_basis_quad (n : ℕ) : quad diagA (basisVec n)=coeff n := by
  rw [quad,diag_basis,real_inner_smul_left,real_inner_self_eq_norm_sq,basis_norm,one_pow,mul_one]

/-- Scaled basis vectors on the exact diagonal ellipsoid boundary. -/
def scaledBasis (n : ℕ) : L2 := (Real.sqrt (coeff n))⁻¹ • basisVec n

theorem scaledBasis_mem (n : ℕ) : scaledBasis n∈diagonal.S := by
  change quad diagA ((Real.sqrt (coeff n))⁻¹ • basisVec n)=1
  rw [quad_smul,diag_basis_quad]
  have hs := Real.sq_sqrt (coeff_pos n).le
  have hne := Real.sqrt_ne_zero'.mpr (coeff_pos n)
  field_simp [hne]
  nlinarith

theorem scaledBasis_q (n : ℕ) : q (scaledBasis n)=1/coeff n := by
  unfold q scaledBasis
  rw [norm_smul,basis_norm,mul_one,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt (coeff_pos n).le,one_div]

theorem scaledBasis_q_tends : Tendsto (fun n=>q (scaledBasis n)) atTop (𝓝 1) := by
  simpa [scaledBasis_q] using coeff_tends.inv₀ (one_ne_zero : (1:ℝ)≠0)

theorem scaledBasis_weak_zero (wc : WeakCompactness L2) : WeakTends scaledBasis 0 := by
  have h0 : Tendsto (fun n=>quad diagonal.B (scaledBasis n)) atTop (𝓝 0) := by
    have h := scaledBasis_q_tends.sub (show Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds)
    rw [sub_self] at h
    refine h.congr ?_
    intro n
    rw [diagonal.quad_B]
    have hQ : quad diagonal.A (scaledBasis n)=1 := scaledBasis_mem n
    simp [hQ,show diagonal.M=1 from rfl]
  exact weak_null_of_quad wc diagonal.B diagonal.B_symm diagonal.B_nonneg
    (fun x hx=>diagonal_no_eigen x ((diagonal.B_zero_iff x).mp hx))
    (fun n=>diagonal.norm_bound_K (diagonal.S_subset_K (scaledBasis_mem n))) h0

theorem diagonal_distance_zero : distSq diagonal.S 0=1 := by
  apply le_antisymm
  · have H : distSq diagonal.S 0≤1 := ge_of_tendsto' scaledBasis_q_tends (fun n=>by
      have hh := distSq_le (x:=(0:L2)) (scaledBasis_mem n)
      simpa [q] using hh)
    exact H
  · simpa [show diagonal.M=1 from rfl] using diagonal.dist_zero_lower

theorem diagonal_no_nearest_zero (wc : WeakCompactness L2) :
    ¬ ∃ z,Nearest diagonal.S 0 z := by
  have H : (0:L2)∈diagonal.B '' interior diagonal.K := by
    refine ⟨0,?_,map_zero _⟩
    rw [diagonal.interior_K]
    simp
  exact (show (0:L2)∈{x : L2 | ¬ ∃ z,Nearest diagonal.S x z} by rwa [diagonal.nonproximal_locus wc diagonal_no_eigen])

/-- The actual closed, bounded, nonconvex ellipsoid counterexample. -/
theorem diagonal_counterexample (wc : WeakCompactness L2) :
    diagonal.S.Nonempty ∧ IsClosed diagonal.S ∧
    (∃ C : ℝ,∀ z∈diagonal.S,‖z‖≤C) ∧ ¬ Convex ℝ diagonal.S ∧
    (∀ x : L2,∃ g : L2,ClarkeSubdiff (distSq diagonal.S) x={g}) ∧
    distSq diagonal.S 0=1 ∧ (¬ ∃ z,Nearest diagonal.S 0 z) ∧
    (∀ n,scaledBasis n∈diagonal.S) ∧ WeakTends scaledBasis 0 ∧ (0:L2)∉diagonal.S :=
  ⟨diagonal.nonempty_S,diagonal.closed_S,
    ⟨_,diagonal.bound_S⟩,diagonal.nonconvex_S,
    fun x=>⟨_,diagonal.clarke_singleton wc diagonal_no_eigen x⟩,
    diagonal_distance_zero,diagonal_no_nearest_zero wc,
    scaledBasis_mem,scaledBasis_weak_zero wc,diagonal.zero_not_S⟩

#print axioms diagA
#print axioms diag_quad_lower
#print axioms diag_norm
#print axioms diagonal_no_eigen
#print axioms scaledBasis_mem
#print axioms scaledBasis_weak_zero
#print axioms diagonal_distance_zero
#print axioms diagonal_counterexample
end JTZ
