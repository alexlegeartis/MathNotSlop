import Energy
open scoped BigOperators Topology
open Filter Set MeasureTheory
namespace Jackson
noncomputable section

theorem derivative_not_identically_zero (j : ℕ) : ∃ x, deriv (Fj j) x≠0 := by
  let y := |D j|+1
  have hy : 0<y := by dsimp [y]; positivity
  have hfar : D j≤y^2 := by
    dsimp [y]
    nlinarith [abs_nonneg (D j),le_abs_self (D j)]
  have hy0 : Fj j y=0 := Fj_far j hfar
  have h0 : Fj j 0=aa (Ws j).w j (SP j).e := Fj_small j (by norm_num)
  have ha : aa (Ws j).w j (SP j).e≠0 := by
    intro hz
    have hh := (SP j).acentral
    rw [hz,abs_zero] at hh
    linarith [(SP j).apos]
  obtain ⟨x,_,hx⟩ := exists_deriv_eq_slope (Fj j) hy
    (Fj_smooth j).continuous.continuousOn
    ((Fj_smooth j).differentiable (by norm_num)).differentiableOn
  refine ⟨x,?_⟩
  rw [hx,hy0,h0,zero_sub,sub_zero]
  exact div_ne_zero (neg_ne_zero.mpr ha) hy.ne'

theorem derivative_energy_pos (j : ℕ) : 0<nrm Wfinal (deriv (Fj j)) := by
  obtain ⟨x,hx⟩ := derivative_not_identically_zero j
  have hc := (Fj_smooth j).continuous_deriv (by norm_num)
  have hW := Wfinal_smooth.continuous
  have hi := compact_energy_integrable hW hc (Fj_compact j).deriv
  have hp : 0<energy Wfinal (deriv (Fj j)) :=
    integral_pos_of_integrable_nonneg_nonzero ((hc.mul hW).pow 2) hi
      (fun x => sq_nonneg _) (pow_ne_zero _ (mul_ne_zero hx (Wfinal_pos x).ne'))
  exact Real.sqrt_pos.2 hp

theorem stage_gap (j : ℕ) {R r : ℝ} (hr : 0<r) (hr₁ : r≤1) (hrR : r≤R) :
    (SP j).a^2*bmass r≤
      (nrm Wfinal (Fj j) - tailNorm Wfinal (Fj j) R)*
        (2*(SP j).K*Real.sqrt totalMass) := by
  let n := nrm Wfinal (Fj j)
  let t := tailNorm Wfinal (Fj j) R
  let a := (SP j).a
  let K := (SP j).K
  have hp : 0<a^2*bmass r := mul_pos (sq_pos_of_pos (SP j).apos) (bmass_pos hr)
  have hn : 0≤n := nrm_nonneg _ _
  have ht : 0≤t := Real.sqrt_nonneg _
  have hc := central_energy_lower j hr hr₁ hrR
  rw [← nrm_sq Wfinal (Fj j),← tailNorm_sq Wfinal (Fj j) R] at hc
  change a^2*bmass r≤n^2-t^2 at hc
  have hnt : t<n := by nlinarith
  have hbound : n≤K*Real.sqrt totalMass := stage_energy_upper j
  change a^2*bmass r≤(n-t)*(2*K*Real.sqrt totalMass)
  calc
    _ ≤ n^2-t^2 := hc
    _ = (n-t)*(n+t) := by ring
    _ ≤ (n-t)*(2*K*Real.sqrt totalMass) := by
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sub_nonneg.mpr hnt.le)

theorem choose_large (d : ℕ) {r : ℝ} (hr : 0<r) (M : ℝ) :
    ∃ j : ℕ, d≤j ∧ 2*max M 0*totalMass < ((j:ℝ)+1)*bmass r := by
  have h := bmass_pos hr
  obtain ⟨n,hn⟩ := exists_nat_gt (2*max M 0*totalMass/bmass r)
  refine ⟨max d n,le_max_left _ _,?_⟩
  have hh := (div_lt_iff₀ h).mp hn
  have hdn : (n:ℝ)≤max d n := by exact_mod_cast le_max_right d n
  exact hh.trans_le (mul_le_mul_of_nonneg_right (by linarith : (n:ℝ)≤(max d n:ℕ)+1) h.le)

theorem counterexample_gap (d : ℕ) {R : ℝ} (hR : 0<R) (M : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      0<nrm Wfinal (deriv f) ∧
      M*nrm Wfinal (deriv f)+tailNorm Wfinal f R < approxError Wfinal f d := by
  let r := min 1 R
  have hr : 0<r := lt_min zero_lt_one hR
  obtain ⟨j,hj,hlarge⟩ := choose_large d hr M
  refine ⟨Fj j,Fj_smooth j,Fj_compact j,derivative_energy_pos j,?_⟩
  rw [approx_eq d j hj]
  let a := (SP j).a
  let K := (SP j).K
  let L : ℝ := ((j:ℝ)+1)*K
  let T := Real.sqrt totalMass
  let D := nrm Wfinal (deriv (Fj j))
  let N := nrm Wfinal (Fj j)
  let Q := tailNorm Wfinal (Fj j) R
  have ha : 0<a := (SP j).apos
  have hK : 0<K := (SP j).Kpos
  have hL : 0<L := by dsimp [L]; positivity
  have hT : 0<T := Real.sqrt_pos.2 totalMass_pos
  have hTsq : T^2=totalMass := Real.sq_sqrt totalMass_pos.le
  have hD : 0<D := derivative_energy_pos j
  have hDU : D≤(a^2/L)*T := derivative_energy_upper j
  have hG : a^2*bmass r≤(N-Q)*(2*K*T) := stage_gap j hr (min_le_left _ _) (min_le_right _ _)
  have hJ : 0<(j:ℝ)+1 := by positivity
  have hlarge' : (2*max M 0*totalMass)/((j:ℝ)+1)<bmass r :=
    (div_lt_iff₀ hJ).mpr (by simpa only [mul_comm (bmass r) ((j:ℝ)+1)] using hlarge)
  have h1 : M*D≤max M 0*D := mul_le_mul_of_nonneg_right (le_max_left _ _) hD.le
  have h2 : max M 0*D≤max M 0*((a^2/L)*T) := mul_le_mul_of_nonneg_left hDU (le_max_right _ _)
  have hden : 0<2*K*T := by positivity
  have hidentity : (max M 0*((a^2/L)*T))*(2*K*T)=a^2*((2*max M 0*totalMass)/((j:ℝ)+1)) := by
    dsimp [L]
    rw [← hTsq]
    field_simp [hK.ne',hJ.ne']
  have hstrict : (M*D)*(2*K*T)<(N-Q)*(2*K*T) := calc
    _ ≤ (max M 0*D)*(2*K*T) := mul_le_mul_of_nonneg_right h1 hden.le
    _ ≤ (max M 0*((a^2/L)*T))*(2*K*T) := mul_le_mul_of_nonneg_right h2 hden.le
    _ = a^2*((2*max M 0*totalMass)/((j:ℝ)+1)) := hidentity
    _ < a^2*bmass r := mul_lt_mul_of_pos_left hlarge' (sq_pos_of_pos ha)
    _ ≤ (N-Q)*(2*K*T) := hG
  have hfin : M*D<N-Q := by
    by_contra! hcontra
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hcontra hden.le)) hstrict
  change M*D+Q<N
  linarith

theorem counterexample_ratio (d : ℕ) {R : ℝ} (hR : 0<R) (M : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      0<nrm Wfinal (deriv f) ∧
      M < (approxError Wfinal f d-tailNorm Wfinal f R)/nrm Wfinal (deriv f) := by
  obtain ⟨f,hs,hc,hd,hg⟩ := counterexample_gap d hR M
  exact ⟨f,hs,hc,hd,(lt_div_iff₀ hd).mpr (by linarith)⟩
end
end Jackson
