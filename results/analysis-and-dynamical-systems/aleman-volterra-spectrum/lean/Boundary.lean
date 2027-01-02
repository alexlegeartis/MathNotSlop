import Symbol
import Height

noncomputable section
open Set Filter MeasureTheory Topology
open scoped Classical
namespace AV

def arc := Icc (-Real.pi) Real.pi
def tailBound (j : ℕ) := 12*(δ j/D j)
def Ctail : ℝ := ∑' j, tailBound j
def boundary (t : ℝ) : ℂ := symbol (sample 1 t)

theorem tail_pos (j : ℕ) : 0≤tailBound j := by unfold tailBound; exact mul_nonneg (by norm_num) (div_nonneg (δ_pos j).le (D_pos j).le)
theorem tail_summable : Summable tailBound := summable_tail.mul_left 12
theorem Ctail_nonneg : 0≤Ctail := tsum_nonneg tail_pos
theorem norm_bound_except (j : ℕ) {r t : ℝ} (hr : 0≤r) (h1 : r≤1) (ht : t∈arc)
    (hE : t∈E j) : ‖atom j (sample r t)‖+Ctail ≥ ‖symbol (sample r t)‖ := by
  let u := fun i : ℕ => if i=j then ‖atom j (sample r t)‖ else tailBound i
  have hu : Summable u := tail_summable.congr_cofinite (by
    change ∀ᶠ i in Filter.cofinite, tailBound i=u i
    rw [Filter.eventually_cofinite]
    exact Set.Finite.subset (Set.finite_singleton j) (by intro i hi; by_contra! hh; simp at hh; apply hi; simp [u,hh]))
  have hle (i : ℕ) : ‖atom i (sample r t)‖ ≤ u i := by
    by_cases h : i=j
    · simp [u,h]
    · simp only [u,if_neg h]
      exact off_E_bound i hr h1 ht (fun hi => h (unique_E hi hE))
  have hs : Summable (fun i => ‖atom i (sample r t)‖) := hu.of_nonneg_of_le (fun i => norm_nonneg _) hle
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hle hu).trans ?_)
  have hu' (i : ℕ) : u i ≤ (if i=j then ‖atom j (sample r t)‖ else 0)+tailBound i := by
    by_cases hi : i=j <;> simp [u,hi,tail_pos]
  have s : Summable (fun i : ℕ => if i=j then ‖atom j (sample r t)‖ else 0) := by
    apply summable_of_ne_finset_zero (s := {j})
    intro i hi; simp at hi; simp [hi]
  refine (hu.tsum_le_tsum hu' (s.add tail_summable)).trans ?_
  rw [s.tsum_add tail_summable,tsum_eq_single j]
  · simp [Ctail]
  · intro i hi; simp [hi]

theorem norm_bound_off {r t : ℝ} (hr : 0≤r) (h1 : r≤1) (ht : t∈arc) (hE : ∀ j, t∉E j) :
    ‖symbol (sample r t)‖ ≤ Ctail := by
  have hle (i : ℕ) : ‖atom i (sample r t)‖≤tailBound i := off_E_bound i hr h1 ht (hE i)
  have hs : Summable (fun i => ‖atom i (sample r t)‖) :=
    tail_summable.of_nonneg_of_le (fun i => norm_nonneg _) hle
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hle tail_summable)

theorem norm_bound_core (j : ℕ) {r t : ℝ} (hr : 0≤r) (h1 : r≤1) (ht : t∈arc) (hJ : t∈J j) :
    ‖symbol (sample r t)‖≤Ctail+n j := by
  have h := norm_bound_except j hr h1 ht (J_subset_E j hJ)
  have hh := atom_height j (by rwa [sample_norm hr] : ‖sample r t‖≤1)
  linarith

theorem norm_bound_noncore {r t : ℝ} (hr : 0≤r) (h1 : r≤1) (ht : t∈arc) (hJ : ∀ j, t∉J j) :
    ‖symbol (sample r t)‖≤Ctail+12 := by
  by_cases h : ∃ j, t∈E j
  · obtain ⟨j,hj⟩ := h
    have hh := atom_tail j hr h1 ht (δ_pos j) (abs_ge_δ_of_notMem (hJ j))
    rw [mul_div_cancel_right₀ _ (δ_pos j).ne'] at hh
    linarith [norm_bound_except j hr h1 ht hj]
  · have hh := norm_bound_off hr h1 ht (by simpa only [not_exists] using h)
    linarith

theorem atom_cont_radial (j : ℕ) (t : ℝ) :
    ContinuousOn (fun r : ℝ => atom j (sample r t)) (Icc 0 1) := by
  unfold atom A
  have hg (s : ℝ) (hs : 0<s) (h1 : s≤1) :
      ContinuousOn (fun r : ℝ => Complex.log (1-(1-(s:ℂ))*(rot (-θ j)*sample r t))) (Icc 0 1) := by
    intro r hr
    apply ContinuousAt.continuousWithinAt
    have hd : (1-(1-(s:ℂ))*(rot (-θ j)*sample r t)) ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      left
      exact hs.trans_le (lower268 (by rw [norm_rot_mul,sample_norm hr.1]; exact hr.2) hs h1).1
    have hc : ContinuousAt (fun r : ℝ => 1-(1-(s:ℂ))*(rot (-θ j)*sample r t)) r := by
      unfold sample; fun_prop
    exact hc.clog hd
  exact (hg _ (δ_pos j) (δ_lt_one j).le).sub (hg _ (ε_pos j) (ε_lt_one j).le)

theorem radial_cont {t : ℝ} (ht : t∈arc) :
    ContinuousOn (fun r : ℝ => symbol (sample r t)) (Icc 0 1) := by
  have hb : ∀ᶠ j in Filter.cofinite, ∀ r∈Icc (0:ℝ) 1, ‖atom j (sample r t)‖≤tailBound j := by
    by_cases h : ∃ j, t∈E j
    · obtain ⟨j,hj⟩ := h
      rw [Filter.eventually_cofinite]
      apply Set.Finite.subset (Set.finite_singleton j)
      intro i hi
      by_contra! hne
      apply hi
      intro r hr
      exact off_E_bound i hr.1 hr.2 ht (fun he => hne (unique_E he hj))
    · exact Filter.Eventually.of_forall (fun i r hr => off_E_bound i hr.1 hr.2 ht (fun hh => h ⟨i,hh⟩))
  apply (tendstoUniformlyOn_tsum_of_cofinite_eventually tail_summable hb).continuousOn
  exact Filter.Frequently.of_forall (fun s => continuousOn_finsetSum s fun i _ => atom_cont_radial i t)

theorem radial_limit {t : ℝ} (ht : t∈arc) :
    Tendsto (fun r : ℝ => symbol (sample r t)) (𝓝[Icc 0 1] 1) (𝓝 (boundary t)) :=
  radial_cont ht 1 (by simp)

end AV
