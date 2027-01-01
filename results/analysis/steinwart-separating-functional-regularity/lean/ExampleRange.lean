import ExampleRoot

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Steinwart.Example
noncomputable section

def test (s : Set ℝ) (hs : MeasurableSet s) : E := densIndicator μ 1 s hs

theorem A_test_upper (P : Pairing) (r c : ℝ) (s : Set ℝ)
    (hs : MeasurableSet s) (hν : μ s ≠ 0) (hh : ∀ x ∈ s, h r x ≤ c) :
    A P r (test s hs) ≤ c := by
  let f := test s hs
  have hf : f ∈ B := densIndicator_mem μ 1 s hs hν
  have hcoe := densIndicator_ae μ 1 s hs
  have hi := integrable_hmul r f
  have hc := (dens_integrable μ 1 f).const_mul c
  have he : c = ∫ x, c*f x ∂μ := by rw [integral_const_mul, hf.2.1, mul_one]
  rw [A_integral, he]
  apply integral_mono_ae hi hc
  filter_upwards [hcoe, hf.1] with x hx hfx
  change h r x * f x ≤ c * f x
  by_cases hxs : x ∈ s
  · exact mul_le_mul_of_nonneg_right (hh x hxs) hfx
  · have hzero : f x = 0 := by
      change f x = s.indicator (fun _ => (μ.real s)⁻¹) x at hx
      rw [hx, indicator_of_notMem hxs]
    simp [hzero]

theorem A_test_lower (P : Pairing) (r c : ℝ) (s : Set ℝ)
    (hs : MeasurableSet s) (hν : μ s ≠ 0) (hh : ∀ x ∈ s, c ≤ h r x) :
    c ≤ A P r (test s hs) := by
  let f := test s hs
  have hf : f ∈ B := densIndicator_mem μ 1 s hs hν
  have hcoe := densIndicator_ae μ 1 s hs
  have hi := integrable_hmul r f
  have hc := (dens_integrable μ 1 f).const_mul c
  have he : c = ∫ x, c*f x ∂μ := by rw [integral_const_mul, hf.2.1, mul_one]
  rw [A_integral, he]
  apply integral_mono_ae hc hi
  filter_upwards [hcoe, hf.1] with x hx hfx
  change c * f x ≤ h r x * f x
  by_cases hxs : x ∈ s
  · exact mul_le_mul_of_nonneg_right (hh x hxs) hfx
  · have hzero : f x = 0 := by
      change f x = s.indicator (fun _ => (μ.real s)⁻¹) x at hx
      rw [hx, indicator_of_notMem hxs]
    simp [hzero]

def left : E := test (Ioo 0 (1/2)) measurableSet_Ioo
theorem left_mem : left ∈ B :=
  densIndicator_mem μ 1 _ measurableSet_Ioo (μ_interval_pos le_rfl (by norm_num) (by norm_num))

theorem left_neg (P : Pairing) (r : ℝ) (hr : -1 < r) : A P r left < 0 := by
  have hA := A_test_upper P r (-1-r) (Ioo 0 (1/2)) measurableSet_Ioo
    (μ_interval_pos le_rfl (by norm_num) (by norm_num)) (by
      intro x hx
      unfold h g
      rw [if_pos hx.2]
      split <;> linarith)
  change A P r left ≤ -1-r at hA
  linarith

theorem left_level (P : Pairing) : Gamma P left = -1 := by
  apply (orient_zero P left_mem (-1)).1
  apply le_antisymm _ (lower_endpoint P left_mem)
  exact A_test_upper P (-1) 0 (Ioo 0 (1/2)) measurableSet_Ioo
    (μ_interval_pos le_rfl (by norm_num) (by norm_num)) (by
      intro x hx
      unfold h g
      rw [if_pos hx.2, if_neg (by linarith [hx.1] : ¬ x < -1)]
      norm_num)

def right (r : ℝ) : E := test (Ioo (max (1/2) r) 1) measurableSet_Ioo
theorem right_mem (r : ℝ) (hr : r < 1) : right r ∈ B :=
  densIndicator_mem μ 1 _ measurableSet_Ioo (μ_interval_pos (le_trans (by norm_num) (le_max_left _ _)) le_rfl
    (max_lt (by norm_num) hr))

theorem right_pos (P : Pairing) (r : ℝ) (hr : r < 1) : 0 < A P r (right r) := by
  have hA := A_test_lower P r (1-r) (Ioo (max (1/2) r) 1) measurableSet_Ioo
    (μ_interval_pos (le_trans (by norm_num) (le_max_left _ _)) le_rfl
      (max_lt (by norm_num) hr)) (by
      intro x hx
      have h₁ : ¬ x < 1/2 := not_lt_of_ge ((le_max_left _ _).trans hx.1.le)
      have h₂ : ¬ x < r := not_lt_of_ge ((le_max_right _ _).trans hx.1.le)
      unfold h g
      rw [if_neg h₁, if_neg h₂]
      linarith)
  change 1-r ≤ A P r (right r) at hA
  linarith

theorem all_levels (P : Pairing) : Gamma P '' B = Ico (-1) 1 := by
  ext r
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact (Gamma_spec P hf).1
  · intro hr
    by_cases h : r = -1
    · exact ⟨left,left_mem,(left_level P).trans h.symm⟩
    · have hneg := left_neg P r (lt_of_le_of_ne hr.1 (fun h' => h h'.symm))
      have hpos := right_pos P r hr.2
      let a := A P r (right r) / (A P r (right r) - A P r left)
      let b := -A P r left / (A P r (right r) - A P r left)
      have hden : 0 < A P r (right r) - A P r left := sub_pos.mpr (hneg.trans hpos)
      have ha : 0 ≤ a := by dsimp [a]; positivity
      have hb : 0 ≤ b := by dsimp [b]; exact div_nonneg (by linarith) hden.le
      have hab : a+b=1 := by dsimp [a,b]; field_simp; ring
      have hm := dens_convex μ 1 left_mem (right_mem r hr.2) ha hb hab
      refine ⟨a • left + b • right r, hm, (orient_zero P hm r).1 ?_⟩
      rw [map_add, map_smul, map_smul]
      simp only [smul_eq_mul]
      dsimp [a,b]
      ring

/-- All source-level kernels are nonzero, not just those in the separated subinterval. -/
theorem H_norm_ne_zero (P : Pairing) {r : ℝ} (hr : r ∈ Ioo (-1) 1) : ‖H r‖ ≠ 0 := by
  intro hn
  have he : H r = 0 := norm_eq_zero.mp hn
  have hneg := left_neg P r hr.1
  simp [A, he] at hneg

def DZ (P : Pairing) (r : ℝ) : E →L[ℝ] ℝ := P.iso (Z r)

theorem DZ_eq (P : Pairing) (r : ℝ) (f : E) :
    DZ P r f = A P r f / ‖H r‖ := by
  simp [DZ, Z, A, div_eq_mul_inv, mul_comm]

def exFamily (P : Pairing) : Family E where
  B := B
  G := Gamma P
  J := Ioo (-1) 1
  Z := DZ P
  convexB := dens_convex μ 1
  pos := by
    intro r hr f hf
    have hn : 0 < ‖H r‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (H_norm_ne_zero P hr))
    rw [DZ_eq, div_pos_iff_of_pos_right hn]
    exact orient_pos P hf r
  neg := by
    intro r hr f hf
    have hn : 0 < ‖H r‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (H_norm_ne_zero P hr))
    rw [DZ_eq]
    constructor
    · intro hh
      apply (orient_neg P hf r).1
      by_contra! h
      exact (not_lt_of_ge (div_nonneg h hn.le)) hh
    · intro hh
      exact div_neg_of_neg_of_pos ((orient_neg P hf r).2 hh) hn
  normOne := by
    intro r hr
    have hn : 0 < ‖H r‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (H_norm_ne_zero P hr))
    rw [DZ, P.iso.norm_map, Z, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le),
      inv_mul_cancel₀ hn.ne']

/-- The L∞ representatives of arbitrary bounded L¹ densities have finite bounds. -/
theorem density_bound {f : E} (hf : f ∈ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
  let f' := hf.2.2.toLp f
  refine ⟨‖f'‖,norm_nonneg _,?_⟩
  filter_upwards [hf.2.2.coeFn_toLp, ae_norm_Linf f'] with x hx₁ hx₂
  rw [← hx₁]
  exact hx₂

/-- Small mixtures in the auxiliary L∞ norm. This is the exact stronger G2
    topology from the source, not merely L¹ closeness. -/
theorem small_mix {f g : E} (hf : f ∈ B) (hg : g ∈ B)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      (1-t) • f + t • g ∈ B ∧
      ∀ᵐ x ∂μ, ‖((1-t) • f + t • g : E) x - f x‖ ≤ ε := by
  obtain ⟨C,hC,hfC⟩ := density_bound hf
  obtain ⟨D,hD,hgD⟩ := density_bound hg
  let t := min (1/2 : ℝ) (ε/(C+D+1))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hε (by linarith))
  have ht' : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨t,ht,ht',dens_convex μ 1 hf hg (by linarith) ht.le (by ring),?_⟩
  filter_upwards [Lp.coeFn_add ((1-t) • f) (t • g), Lp.coeFn_smul (1-t) f, Lp.coeFn_smul t g,
    hfC,hgD] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, Pi.add_apply, h₂,h₃]
  change ‖(1-t)*f x + t*g x - f x‖ ≤ ε
  have heq : (1-t)*f x + t*g x - f x = t * (g x-f x) := by ring
  rw [heq, norm_mul, Real.norm_eq_abs, abs_of_pos ht]
  have hdiff : ‖g x - f x‖ ≤ D+C := (norm_sub_le _ _).trans (add_le_add h₅ h₄)
  have htub : t ≤ ε/(C+D+1) := min_le_right _ _
  have hprod := (le_div_iff₀ (by linarith : 0 < C+D+1)).1 htub
  exact (mul_le_mul_of_nonneg_left hdiff ht.le).trans (by nlinarith)

theorem G2 (P : Pairing) {f : E} (hf : f ∈ B) (hr : Gamma P f ∈ Ioo (-1) 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ fminus ∈ B, ∃ fplus ∈ B,
      Gamma P fminus < Gamma P f ∧ Gamma P f < Gamma P fplus ∧
      (∀ᵐ x ∂μ, ‖fminus x - f x‖ ≤ ε) ∧ (∀ᵐ x ∂μ, ‖fplus x - f x‖ ≤ ε) := by
  let r := Gamma P f
  obtain ⟨t,ht,ht',htB,htnorm⟩ := small_mix hf left_mem ε hε
  obtain ⟨u,hu,hu',huB,hunorm⟩ := small_mix hf (right_mem r hr.2) ε hε
  refine ⟨_,htB,_,huB,(orient_neg P htB r).1 ?_,(orient_pos P huB r).1 ?_,htnorm,hunorm⟩
  · rw [map_add, map_smul, map_smul, (Gamma_spec P hf).2]
    simp only [smul_eq_mul, mul_zero, zero_add]
    exact mul_neg_of_pos_of_neg ht (left_neg P r hr.1)
  · rw [map_add, map_smul, map_smul, (Gamma_spec P hf).2]
    simp only [smul_eq_mul, mul_zero, zero_add]
    exact mul_pos hu (right_pos P r hr.2)

end
end Steinwart.Example
