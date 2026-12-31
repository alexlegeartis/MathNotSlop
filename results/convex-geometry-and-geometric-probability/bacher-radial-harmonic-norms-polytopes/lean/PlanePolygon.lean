import CircleInjectivity
import Mathlib.Analysis.Convex.Basic
open scoped BigOperators Real InnerProductSpace
open Set Function Bornology
namespace Bacher
noncomputable section

def planeBase (n : ℕ) : Set ℂ := {z|∀i : Fin n,⟪normal n (i.val:ℤ),z⟫_ℝ≤1}

theorem normal_index_reduce {n : ℕ} (hn : 0<n) (j : ℤ) : ∃i : Fin n,normal n j=normal n (i.val:ℤ) := by
  have hnp : (0:ℤ)<n := by exact_mod_cast hn
  let r:=j%(n:ℤ)
  have hr0 : 0≤r := Int.emod_nonneg _ hnp.ne'
  have hrn : r<n := Int.emod_lt_of_pos _ hnp
  let i : Fin n := ⟨r.toNat,(Int.toNat_lt hr0).mpr hrn⟩
  refine ⟨i,?_⟩
  change normal n j=normal n (r.toNat:ℤ)
  rw [Int.toNat_of_nonneg hr0]
  exact (normal_mod hn j).symm

theorem middle_index_reduce {n : ℕ} (hn : 0<n) (j : ℤ) : ∃i : Fin n,middle n j=middle n (i.val:ℤ) := by
  have hnp : (0:ℤ)<n := by exact_mod_cast hn
  let r:=j%(n:ℤ)
  have hr0 : 0≤r := Int.emod_nonneg _ hnp.ne'
  have hrn : r<n := Int.emod_lt_of_pos _ hnp
  let i : Fin n := ⟨r.toNat,(Int.toNat_lt hr0).mpr hrn⟩
  refine ⟨i,?_⟩
  change middle n j=middle n (r.toNat:ℤ)
  rw [Int.toNat_of_nonneg hr0]
  exact (middle_mod hn j).symm

theorem base_all_int {n : ℕ} (hn : 0<n) {z : ℂ} (hz : z∈planeBase n) (j : ℤ) : ⟪normal n j,z⟫_ℝ≤1 := by
  obtain ⟨i,hi⟩ := normal_index_reduce hn j
  rw [hi]; exact hz i

theorem base_convex (n : ℕ) : Convex ℝ (planeBase n) := by
  intro x hx y hy a b ha hb hab i
  simp only [inner_add_right,real_inner_smul_right]
  calc
    _≤a*1+b*1 := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
    _=1 := by linarith

theorem base_closed (n : ℕ) : IsClosed (planeBase n) := by
  have he : planeBase n=⋂i : Fin n,{z|⟪normal n (i.val:ℤ),z⟫_ℝ≤1} := by ext z; simp [planeBase]
  rw [he]
  exact isClosed_iInter fun i=>isClosed_le (continuous_const.inner continuous_id) continuous_const

theorem base_unit_ball (n : ℕ) : Metric.closedBall (0:ℂ) 1⊆planeBase n := by
  intro z hz i
  have h := real_inner_le_norm (normal n (i.val:ℤ)) z
  rw [normal_norm,one_mul] at h
  exact h.trans (by simpa [Metric.mem_closedBall,dist_zero_right] using hz)

theorem base_nonempty (n : ℕ) : (planeBase n).Nonempty := ⟨0,base_unit_ball n (Metric.mem_closedBall_self zero_le_one)⟩

theorem inner_complex_coords (x y : ℂ) : ⟪x,y⟫_ℝ=x.re*y.re+x.im*y.im := by
  simp [Complex.inner,Complex.mul_re]; ring

theorem base_abs_inner {n : ℕ} (hn : 0<n) (he : Even n) {z : ℂ} (hz : z∈planeBase n) (j : ℤ) : |⟪normal n j,z⟫_ℝ|≤1 := by
  rw [abs_le]
  refine ⟨?_,base_all_int hn hz j⟩
  have H := base_all_int hn hz (j+(n/2:ℕ))
  rw [normal_half n hn he j,inner_neg_left] at H
  linarith

theorem base_compact {n : ℕ} (hn : 2<n) (he : Even n) : IsCompact (planeBase n) := by
  apply Metric.isCompact_of_isClosed_isBounded (base_closed n)
  apply (Metric.isBounded_closedBall (x:=(0:ℂ)) (r:=1+2/(normal n 1).im)).subset
  intro z hz
  have hre := base_abs_inner (show 0<n by omega) he hz 0
  rw [normal_zero,inner_complex_coords] at hre
  simp at hre
  have h1 := base_abs_inner (show 0<n by omega) he hz 1
  rw [inner_complex_coords] at h1
  have hpos := normal_one_im_pos hn
  have hcos : |(normal n 1).re|≤1 := by simpa [normal_norm] using Complex.abs_re_le_norm (normal n 1)
  have hprod : |(normal n 1).re*z.re|≤1 := by
    rw [abs_mul]; exact mul_le_one₀ hcos (abs_nonneg _) hre
  have hB : |(normal n 1).im*z.im|≤2 := by
    have H := abs_add_le ((normal n 1).re*z.re+(normal n 1).im*z.im) (-((normal n 1).re*z.re))
    rw [show (normal n 1).re*z.re+(normal n 1).im*z.im+-((normal n 1).re*z.re)=(normal n 1).im*z.im by ring,abs_neg] at H
    linarith
  rw [abs_mul,abs_of_pos hpos] at hB
  have him : |z.im|≤2/(normal n 1).im := (le_div_iff₀ hpos).2 (by nlinarith)
  have hnorm : ‖z‖≤|z.re|+|z.im| := by
    have H := norm_add_le (z.re:ℂ) ((z.im:ℂ)*Complex.I)
    simpa [Complex.re_add_im,norm_mul,Complex.norm_real,Real.norm_eq_abs] using H
  change dist z 0≤_
  rw [dist_zero_right]; linarith

def vertex (n : ℕ) (j : ℤ) : ℂ := radius n•middle n j
theorem vertex_mem {n : ℕ} (hn : 2<n) (j : ℤ) : vertex n j∈planeBase n := by
  intro i
  rw [vertex,real_inner_smul_right,real_inner_comm]
  have hr : 0≤radius n := (zero_lt_one.trans (radius_gt_one hn)).le
  exact (mul_le_mul_of_nonneg_left (n_inner_w_bound hn j i.val) hr).trans (radius_mul_cos hn).le

theorem vertex_support {n : ℕ} (hn : 2<n) (j : ℤ) : ⟪middle n j,vertex n j⟫_ℝ=radius n := by
  rw [vertex,real_inner_smul_right,real_inner_self_eq_norm_sq,middle_norm]; ring

theorem middle_support_bound {n : ℕ} (hn : 2<n) {z : ℂ} (hz : z∈planeBase n) (j : ℤ) :
    ⟪middle n j,z⟫_ℝ≤radius n := by
  have H := add_le_add (base_all_int (show 0<n by omega) hz j) (base_all_int (show 0<n by omega) hz (j+1))
  rw [← inner_add_left,n_midpoint,real_inner_smul_left] at H
  have hpos := theta_cos_pos hn
  have R := radius_mul_cos hn
  nlinarith [mul_le_mul_of_nonneg_right (show (0:ℝ)≤radius n by exact (zero_lt_one.trans (radius_gt_one hn)).le) hpos.le]

theorem normal_pair_separates {n : ℕ} (hn : 2<n) (j : ℤ) (z : ℂ)
    (h0 : ⟪normal n j,z⟫_ℝ=0) (h1 : ⟪normal n (j+1),z⟫_ℝ=0) : z=0 := by
  let y := star (normal n j)*z
  have hy0 : y.re=0 := by simpa [y,Complex.inner,mul_comm] using h0
  have hy1 : (star (normal n 1)*y).re=0 := by
    rw [← normal_mul, Complex.inner,map_mul] at h1
    convert h1 using 1 <;> simp [y] <;> ring
  have hpos := normal_one_im_pos hn
  have hyi : y.im=0 := by
    simp [Complex.mul_re,hy0] at hy1
    exact hy1.resolve_left hpos.ne'
  have hy : y=0 := by apply Complex.ext <;> simp [hy0,hyi]
  unfold y at hy
  have hne : star (normal n j)≠0 := by intro H; have hh:=normal_norm n j; have he := star_eq_zero.mp H; rw [he,norm_zero] at hh; norm_num at hh
  exact (mul_eq_zero.mp hy).resolve_left hne

/-- The midpoint support maximum is attained only at its corresponding
vertex: equality forces both adjacent normal inequalities to be active. -/
theorem middle_support_unique {n : ℕ} (hn : 2<n) {z : ℂ} (hz : z∈planeBase n) (j : ℤ)
    (he : ⟪middle n j,z⟫_ℝ=radius n) : z=vertex n j := by
  have hsum : ⟪normal n j,z⟫_ℝ+⟪normal n (j+1),z⟫_ℝ=2 := by
    rw [← inner_add_left,n_midpoint,real_inner_smul_left,he]
    have H:=radius_mul_cos hn
    nlinarith
  have h0 := base_all_int (show 0<n by omega) hz j
  have h1 := base_all_int (show 0<n by omega) hz (j+1)
  have hV := vertex_mem hn j
  have hsumV : ⟪normal n j,vertex n j⟫_ℝ+⟪normal n (j+1),vertex n j⟫_ℝ=2 := by
    rw [← inner_add_left,n_midpoint,real_inner_smul_left,vertex_support hn]
    nlinarith [radius_mul_cos hn]
  have hv0 := base_all_int (show 0<n by omega) hV j
  have hv1 := base_all_int (show 0<n by omega) hV (j+1)
  have H := normal_pair_separates hn j (z-vertex n j) (by rw [inner_sub_right]; linarith) (by rw [inner_sub_right]; linarith)
  exact sub_eq_zero.mp H
end
end Bacher
