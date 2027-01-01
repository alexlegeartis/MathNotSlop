import Cells
import Mathlib.Tactic.FieldSimp
namespace Hoehner
open Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {N : ℕ} [NeZero N]
lemma patch_side (a b : Fin N → E) (i j : Fin N) (hne : i ≠ j)
    (hb : ∀ k u, strictWin a k u → ⟪b k,(u:E)⟫_ℝ=score b u)
    (m z : E) (hm : ⟪a i-a j,m⟫_ℝ = 0)
    (hs : ∀ k, k ≠ i → k ≠ j → ⟪a k,m⟫_ℝ < ⟪a i,m⟫_ℝ)
    (hz : 0 < ⟪a i-a j,z⟫_ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ ⟪b i-b j,m+t • z⟫_ℝ := by
  have ht : Tendsto (fun t : ℝ => m+t • z) (𝓝[>] 0) (𝓝 m) := by
    have hc : Continuous (fun t : ℝ => m+t • z) := by fun_prop
    have he := (hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
    simpa only [zero_smul,add_zero] using he
  have hw : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ k, k ≠ i → ⟪a k,m+t • z⟫_ℝ < ⟪a i,m+t • z⟫_ℝ := by
    rw [Filter.eventually_all]
    intro k
    by_cases h : k=i
    · exact Eventually.of_forall (fun _ hk => (hk h).elim)
    by_cases h' : k=j
    · subst k
      filter_upwards [self_mem_nhdsWithin] with t ht'
      have hx : 0 < ⟪a i-a j,m+t • z⟫_ℝ := by
        rw [inner_add_right,hm,zero_add,real_inner_smul_right]
        exact mul_pos ht' hz
      rw [inner_sub_left] at hx
      exact fun _ => sub_pos.mp hx
    have op : IsOpen {x : E | ⟪a k,x⟫_ℝ < ⟪a i,x⟫_ℝ} :=
      isOpen_lt (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
    filter_upwards [ht (op.mem_nhds (hs k h h'))] with t ht'
    exact fun _ => ht'
  filter_upwards [hw] with t h
  let w := m+t • z
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr (by
    intro hw0
    have hh : ⟪a j,w⟫_ℝ < ⟪a i,w⟫_ℝ := h j hne.symm
    simp [hw0] at hh)
  let u := asUnit (‖w‖⁻¹ • w) (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne'])
  have hu : strictWin a i u := by
    intro k hk
    simp only [u,asUnit_coe,real_inner_smul_right]
    exact mul_lt_mul_of_pos_left (h k hk) (inv_pos.mpr hn)
  have hh := (score_ge b u j).trans (hb i u hu).ge
  simp only [u,asUnit_coe,real_inner_smul_right] at hh
  rw [inner_sub_left]
  exact sub_nonneg.mpr (le_of_mul_le_mul_left hh (inv_pos.mpr hn))
end Hoehner
