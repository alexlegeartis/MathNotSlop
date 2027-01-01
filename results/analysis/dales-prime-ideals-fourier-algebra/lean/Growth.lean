import Model
import Mathlib.Analysis.SpecificLimits.Basic
open Set Filter Topology
namespace Dales
noncomputable section
variable {Γ B : Type*} [AddCommGroup Γ] [NormedCommRing B] [NormedAlgebra ℂ B]
variable (D : Data Γ B) (W : Windows D)
def quotientBlock (u : B) (n k : ℕ) : B :=
  synth D (W.support n) (fun γ => (D.ev (W.w n) γ)^(k+1)/D.ev u γ)
theorem block_eval (u : B) (n k : ℕ) (γ : Γ) :
    D.ev (quotientBlock D W u n k) γ = (D.ev (W.w n) γ)^(k+1)/D.ev u γ := by
  classical
  rw [quotientBlock,synth_ev]
  split_ifs with h
  · rfl
  · have hh : D.ev (W.w n) γ=0 := by
      by_contra hn
      exact h ((W.exact_support n γ).2 hn)
    simp [hh]
theorem block_growth (hclosed : ∀ C : ℝ, 0≤C → IsClosed (coeffBall D C))
    {u : B} (hunit : ¬IsUnit u) (hu : ∀ γ, D.ev u γ≠0) (k : ℕ) :
    Tendsto (fun n => ‖quotientBlock D W u n k‖) atTop atTop := by
  have H : Tendsto (fun n => D.ev (quotientBlock D W u n k)) atTop (𝓝 (fun γ => 1/D.ev u γ)) := by
    apply tendsto_pi_nhds.2
    intro γ
    simp_rw [block_eval]
    simpa using ((W.converges γ).pow (k+1)).div_const (D.ev u γ)
  have noinv : ∀ C : ℝ, (fun γ => 1/D.ev u γ) ∉ coeffBall D C := by
    intro C
    rintro ⟨b,hb,hb'⟩
    apply hunit
    apply IsUnit.of_mul_eq_one b
    apply D.inj
    funext γ
    have hh := congrFun hb' γ
    simp only [ev_mul,ev_one,← hh]
    field_simp [hu γ]
  apply tendsto_atTop.2
  intro C
  have hc : ∀ᶠ n in atTop, ¬‖quotientBlock D W u n k‖ ≤ max C 0 := by
    by_contra h
    have hfreq : ∃ᶠ n in atTop, ‖quotientBlock D W u n k‖ ≤ max C 0 := by
      simpa only [not_eventually,not_not] using h
    have hmem : ∃ᶠ n in atTop, D.ev (quotientBlock D W u n k) ∈ coeffBall D (max C 0) :=
      hfreq.mono fun n hn => ⟨_,hn,rfl⟩
    exact noinv _ ((hclosed _ (le_max_right _ _)).mem_of_frequently_of_tendsto hmem H)
  exact hc.mono fun n h => (le_max_left _ _).trans (lt_of_not_ge h).le

def epsilon (j : ℕ) : ℝ := (1/2:ℝ)^(j+1)
theorem eps_pos (j : ℕ) : 0<epsilon j := by unfold epsilon; positivity
theorem eps_sum : Summable epsilon := by
  change Summable (fun j : ℕ => (1/2:ℝ)^(j+1))
  simp_rw [pow_succ]
  exact (summable_geometric_of_lt_one (show 0≤(1/2:ℝ) by norm_num) (by norm_num)).mul_right (1/2:ℝ)
theorem choose_blocks (hclosed : ∀ C : ℝ, 0≤C → IsClosed (coeffBall D C))
    {u : B} (hunit : ¬IsUnit u) (hu : ∀ γ, D.ev u γ≠0) :
    ∃ N : ℕ→ℕ, ∀ j k : ℕ, k≤j → (epsilon j)^k * ‖quotientBlock D W u (N j) k‖ > (j:ℝ)+1 := by
  have H (j k : ℕ) : ∀ᶠ n in atTop,
      (epsilon j)^k * ‖quotientBlock D W u n k‖ > (j:ℝ)+1 := by
    have hp : 0<(epsilon j)^k := pow_pos (eps_pos j) _
    have H := (tendsto_atTop.1 (block_growth D W hclosed hunit hu k)) (((j:ℝ)+2)/(epsilon j)^k)
    filter_upwards [H] with n hn
    have hh := (div_le_iff₀ hp).1 hn
    linarith [mul_comm ((epsilon j)^k) ‖quotientBlock D W u n k‖]
  have E (j : ℕ) : ∃ n : ℕ, ∀ k≤j, (epsilon j)^k * ‖quotientBlock D W u n k‖ > (j:ℝ)+1 := by
    have A : ∀ᶠ n in atTop, ∀ k∈Finset.range (j+1), (epsilon j)^k * ‖quotientBlock D W u n k‖ > (j:ℝ)+1 :=
      (eventually_all_finset _).2 fun k _ => H j k
    obtain ⟨n,hn⟩ := A.exists
    exact ⟨n,fun k hk => hn k (Finset.mem_range.mpr (by omega))⟩
  exact ⟨fun j => (E j).choose,fun j => (E j).choose_spec⟩
end
end Dales
