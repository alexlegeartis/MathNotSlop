import TV
import Limit
open Filter Topology
namespace Footrule
noncomputable section

/-- From identity, uniformly in t≤c(θ)n² and all sufficiently large n,
actual TV is at least 1/2. This directly implies the quarter-mixing lower bound. -/
theorem quadratic_obstruction {θ:ℝ} (hθ:0<θ) (h1:θ<1):
    ∃ c:ℝ,0<c ∧ ∃ N:ℕ,∀ n≥N,∀ t:ℕ,(t:ℝ)≤c*(n:ℝ)^2 → 1/2≤dId n θ t := by
  obtain ⟨k,hk,hgeo⟩:=exists_quarter (r:=θ^2) (sq_pos_of_pos hθ)
  let C:=exitCoefficient θ (2*k)
  have hC:0<C:=exitCoefficient_pos hθ h1 _
  let c:ℝ:=1/(4*C)
  have hc:0<c:=by dsimp [c]; positivity
  refine ⟨c,hc,2*k,fun n hn t ht=>?_⟩
  have hn0:0<n:=by omega
  have hnR:0<(n:ℝ):=by exact_mod_cast hn0
  have hrat:(t:ℝ)/(n:ℝ)^2≤c:=(div_le_iff₀ (sq_pos_of_pos hnR)).mpr ht
  have hh:=mul_le_mul_of_nonneg_right hrat hC.le
  have hcC:c*C=1/4 := by dsimp [c]; field_simp [hC.ne']
  rw [hcC] at hh
  have H:=lower_bound n k t hθ h1 hn0 hn
  change 1-((1+θ^2)^k)⁻¹-(t:ℝ)/(n:ℝ)^2*C≤dId n θ t at H
  linarith only [hgeo,hh,H]

/-- Any quarter-mixing time (the least such time, if finite, included)
is bounded below by a fixed positive multiple of n². No convergence theorem
or upper bound is assumed. -/
theorem quarter_mixing_lower {θ:ℝ} (hθ:0<θ) (h1:θ<1):
    ∃ c:ℝ,0<c ∧ ∃ N:ℕ,∀ n≥N,∀ t:ℕ,dId n θ t≤1/4 → c*(n:ℝ)^2<(t:ℝ) := by
  obtain ⟨c,hc,N,H⟩:=quadratic_obstruction hθ h1
  refine ⟨c,hc,N,fun n hn t ht=>?_⟩
  by_contra! hbad
  linarith only [H n hn t hbad,ht]

/-- The asserted TV→1 for every subquadratic sequence of raw steps, for the
literal Metropolis chain on all permutations and every fixed θ∈(0,1). -/
theorem subquadratic_distance_one {θ:ℝ} (hθ:0<θ) (h1:θ<1) (t:ℕ→ℕ)
    (ht:Tendsto (fun n=>(t n:ℝ)/(n:ℝ)^2) atTop (𝓝 0)):
    Tendsto (fun n=>dId n θ (t n)) atTop (𝓝 1) := by
  apply tv_limit (r:=θ^2) (sq_pos_of_pos hθ) (fun k=>exitCoefficient θ (2*k))
    (fun n=>(t n:ℝ)/(n:ℝ)^2) (fun n=>dId n θ (t n)) ht
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact dId_le_one hn hθ h1 _
  · intro k hk n hn
    have H:=lower_bound n k (t n) hθ h1 (by omega) hn
    linarith only [H]

/-- Every O(n log n) identity-start proposal sequence remains at distance
converging to one, so the proposed sufficiency fails. -/
theorem nlogn_distance_one {θ:ℝ} (hθ:0<θ) (h1:θ<1) (t:ℕ→ℕ) {C:ℝ}
    (h:∀ᶠ n in atTop,(t n:ℝ)≤C*(n:ℝ)*Real.log (n:ℝ)):
    Tendsto (fun n=>dId n θ (t n)) atTop (𝓝 1) :=
  subquadratic_distance_one hθ h1 t (nlogn_ratio h)

/-- Explicit negation of existence of a constant n log n upper bound on the
identity-start quarter-mixing time, even allowing a different integer time
for every n. -/
theorem no_nlogn_sufficiency {θ:ℝ} (hθ:0<θ) (h1:θ<1):
    ¬∃ C:ℝ,∀ᶠ n:ℕ in atTop,∃ t:ℕ,(t:ℝ)≤C*(n:ℝ)*Real.log (n:ℝ) ∧ dId n θ t≤1/4 := by
  rintro ⟨C,H⟩
  obtain ⟨c,hc,N,hq⟩:=quadratic_obstruction hθ h1
  have hlim : Tendsto (fun n:ℕ=>C*(Real.log (n:ℝ)/(n:ℝ))) atTop (𝓝 0):=by
    simpa using log_ratio_limit.const_mul C
  obtain ⟨n,hbound,hnN,hn0,hsmall⟩:=
    (H.and ((eventually_ge_atTop N).and ((eventually_gt_atTop (0:ℕ)).and (hlim.eventually (eventually_lt_nhds hc))))).exists
  obtain ⟨t,ht,htv⟩:=hbound
  have hnR:0<(n:ℝ):=by exact_mod_cast (show 0<n from hn0)
  have E:C*(n:ℝ)*Real.log (n:ℝ)=C*(Real.log (n:ℝ)/(n:ℝ))*(n:ℝ)^2:=by field_simp [hnR.ne']
  have hb:(t:ℝ)≤c*(n:ℝ)^2 := ht.trans (by rw [E]; exact mul_le_mul_of_nonneg_right hsmall.le (sq_nonneg _))
  linarith only [htv,hq n hnN t hb]

#print axioms energy_real
#print axioms label_kernel_eq
#print axioms accept_min_ratio
#print axioms kernel_row_sum
#print axioms kernel_balance
#print axioms stationary_pi
#print axioms pi_prefix
#print axioms exit_prob_bound
#print axioms law_prefix_survival
#print axioms exact_original_bound
#print axioms quadratic_obstruction
#print axioms quarter_mixing_lower
#print axioms subquadratic_distance_one
#print axioms nlogn_distance_one
#print axioms no_nlogn_sufficiency
end
end Footrule
