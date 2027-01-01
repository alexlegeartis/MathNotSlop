import WitnessGeom

noncomputable section
open MeasureTheory Set Filter Matrix
open scoped BigOperators ENNReal NNReal Topology
namespace Haddad
variable {n : ℕ}
lemma coordinate_good (i : Fin n) : ∀ᵐ x : V n ∂volume, x i ≠ 0 ∧ |x i| ≠ 1 := by
  have h0 := Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure ℝ)) i 0
  have h1 := Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure ℝ)) i 1
  have h_1 := Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure ℝ)) i (-1)
  filter_upwards [h0,h1,h_1] with x hx0 hx1 hx_1
  refine ⟨hx0,?_⟩
  intro h; by_cases hs : 0 ≤ x i
  · rw [abs_of_nonneg hs] at h; exact hx1 h
  · rw [abs_of_neg (lt_of_not_ge hs)] at h; exact hx_1 (by linarith)

lemma pair_ae_ne {i j : Fin n} (hij : i≠j) : ∀ᵐ x : V n ∂volume, x i ≠ x j ∧ x i ≠ -x j := by
  let F : V n →ₗ[ℝ] ℝ := LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) i - LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) j
  let G : V n →ₗ[ℝ] ℝ := LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) i + LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℝ) j
  have hF : F.ker ≠ ⊤ := by
    intro h; have he : axis i ∈ F.ker := by rw [h]; trivial
    have he' : F (axis i) = 0 := LinearMap.mem_ker.mp he
    simp [F,axis,hij.symm] at he'
  have hG : G.ker ≠ ⊤ := by
    intro h; have he : axis i ∈ G.ker := by rw [h]; trivial
    have he' : G (axis i) = 0 := LinearMap.mem_ker.mp he
    simp [G,axis,hij.symm] at he'
  have hFn : ∀ᵐ x : V n ∂volume, x ∉ F.ker := by
    apply ae_iff.mpr
    rw [show {x : V n | ¬ x∉F.ker} = (F.ker : Set (V n)) from by ext; simp]
    exact Measure.addHaar_submodule volume F.ker hF
  have hGn : ∀ᵐ x : V n ∂volume, x ∉ G.ker := by
    apply ae_iff.mpr
    rw [show {x : V n | ¬ x∉G.ker} = (G.ker : Set (V n)) from by ext; simp]
    exact Measure.addHaar_submodule volume G.ker hG
  filter_upwards [hFn,hGn] with x hx hy
  constructor
  · intro h; apply hx; simp [F,LinearMap.mem_ker,h]
  · intro h; apply hy; simp [G,LinearMap.mem_ker,h]

lemma pair_abs_ae_ne {i j : Fin n} (hij : i ≠ j) : ∀ᵐ x : V n ∂volume, |x i| ≠ |x j| := by
  filter_upwards [pair_ae_ne hij] with x hx
  intro h
  have he : (x i - x j) * (x i + x j) = 0 := by
    have hh := congrArg (fun z : ℝ => z^2) h
    simp only [sq_abs] at hh
    nlinarith
  rcases mul_eq_zero.mp he with h|h
  · exact hx.1 (by linarith)
  · exact hx.2 (by linarith)

lemma ae_tent_derivative [Nonempty (Fin n)] :
    ∀ᵐ x : V n ∂volume, HasFDerivAt tent (gradCLM (tg x)) x := by
  have hc : ∀ᵐ x : V n ∂volume, ∀ i, x i ≠ 0 ∧ |x i| ≠ 1 := ae_all_iff.mpr coordinate_good
  have ht : ∀ᵐ x : V n ∂volume, ∀ i j : Fin n, i≠j → |x i| ≠ |x j| := by
    apply ae_all_iff.mpr; intro i
    apply ae_all_iff.mpr; intro j
    by_cases h : i=j
    · filter_upwards with x hh; exact False.elim (hh h)
    · filter_upwards [pair_abs_ae_ne h] with x hx _; exact hx
  filter_upwards [hc,ht] with x hco hti
  obtain ⟨i,hi⟩ := (IsGreatest.pi_norm x).1
  change ‖x i‖ = ‖x‖ at hi
  rw [Real.norm_eq_abs] at hi
  by_cases hout : 1 < ‖x‖
  · exact tent_deriv_outside hout
  · have hlt : |x i| < 1 := lt_of_le_of_ne (by rw [hi]; exact le_of_not_gt hout) (hco i).2
    have hact : x ∈ active i := by
      refine ⟨abs_pos.mpr (hco i).1,hlt,?_⟩
      intro j hj
      have hj' : |x j| ≤ |x i| := by rw [hi]; exact norm_le_pi_norm x j
      exact lt_of_le_of_ne hj' (hti j i hj)
    exact tent_deriv_active hact

lemma tent_sobolev [Nonempty (Fin n)] (lip : LipSobolev n) {p : ℝ} (hp : 1 ≤ p) :
    Sobolev p (tent : V n → ℝ) tg :=
  lip p hp tent tg tent_lipschitz tent_compact tg_measurable ae_tent_derivative

end Haddad
