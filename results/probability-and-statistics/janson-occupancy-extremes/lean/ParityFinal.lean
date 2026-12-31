import ParityTilt
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset
namespace Janson
noncomputable section

theorem pm_tendsto : Tendsto pm atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop b] with j hj
  unfold pm
  omega

theorem pn_gt_pm (j : ℕ) : pm j<pn j := by
  unfold pn
  simpa using Nat.pow_lt_pow_right (pm_gt_one j) (show (1:ℕ)<4 by decide)

theorem pn_tendsto : Tendsto pn atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [(tendsto_atTop.mp pm_tendsto b)] with j hj
  exact hj.trans (pn_gt_pm j).le

theorem sparse_ratio_pm_pn : Tendsto (fun j : ℕ => (pm j:ℝ)/(pn j:ℝ)) atTop (𝓝 0) := by
  have H : Tendsto (fun j : ℕ => (1:ℝ)/(pm j:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp pm_tendsto)
  have E (j : ℕ) : (pm j:ℝ)/(pn j:ℝ) = ((1:ℝ)/(pm j:ℝ))^3 := by
    have Hpos : 0<(pm j:ℝ) := by exact_mod_cast pm_pos j
    simp only [pn,Nat.cast_pow]
    field_simp
  simpa only [E,zero_pow (by decide : 3≠0)] using H.pow 3

/-- The actual weighted-allocation maximum and independent tilted
    maximum are separated by an event of probability tending to one
    versus zero, along odd m and n=m^4. -/
theorem pinned_sparse_refutation (prior : TiltInteriorPrior) :
    ∃ (t : ℕ→ℝ) (ht : ∀ j,0<t j) (ht2 : ∀ j,t j<1/2),
      (∀ j, meanE (parityTilt (t j) (ht j) (by linarith [ht2 j]))=ENNReal.ofReal ((pm j:ℝ)/(pn j:ℝ))) ∧
      Tendsto pm atTop atTop ∧ Tendsto pn atTop atTop ∧
      Tendsto (fun j : ℕ => (pm j:ℝ)/(pn j:ℝ)) atTop (𝓝 0) ∧
      (∀ j,0<Z parityW (pn j) (pm j) (pm j)) ∧
      (∀ j,maxProb parityW (pn j) (pm j) 3=1) ∧
      Tendsto (fun j => (((iid (parityTilt (t j) (ht j) (by linarith [ht2 j])) (pn j)).prob
        {x | ∃ i : Fin (pn j),3≤x i}).toReal)) atTop (𝓝 0) := by
  choose t ht ht2 hm using parity_parameters prior
  refine ⟨t,ht,ht2,hm,pm_tendsto,pn_tendsto,sparse_ratio_pm_pn,?_,?_,?_⟩
  · intro j; exact parity_odd_mass_pos (pn_gt_pm j) le_rfl
  · intro j; exact parity_alloc_max (pn j) j (pn_gt_pm j)
  · let f := fun j => (((iid (parityTilt (t j) (ht j) (by linarith [ht2 j])) (pn j)).prob
        {x | ∃ i : Fin (pn j),3≤x i}).toReal)
    have H (j : ℕ) : (f j)^2≤4/(pm j:ℝ) := independent_parity_bound j (ht j) (ht2 j) (hm j)
    have Hlim : Tendsto (fun j => (4:ℝ)/(pm j:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp pm_tendsto)
    apply tendsto_order.mpr
    constructor
    · intro a ha; exact Eventually.of_forall (fun j => ha.trans_le ENNReal.toReal_nonneg)
    · intro b hb
      filter_upwards [Hlim.eventually (gt_mem_nhds (sq_pos_of_pos hb))] with j hj
      exact lt_of_not_ge (fun hh => (not_lt_of_ge (pow_le_pow_left₀ hb.le hh 2)) ((H j).trans_lt hj))
end
end Janson

