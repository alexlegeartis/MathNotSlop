import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open Filter Topology
namespace Germs

lemma lead (E : ℝ → ℝ) (he : AnalyticAt ℝ E 0) (M : ℝ) :
    ∃ (k : ℕ) (g : ℝ → ℝ), ContinuousAt g 0 ∧ (g 0 ≠ 0 ∨ M < 2*(k:ℝ)) ∧
      ∀ᶠ u in 𝓝[>] (0:ℝ), E (u^2) = u^(2*(k:ℝ)) * g u := by
  by_cases z : ∀ᶠ x in 𝓝 (0:ℝ), E x = 0
  · obtain ⟨k,hk⟩ := exists_nat_gt M
    refine ⟨k,fun _ => 0,continuousAt_const,Or.inr (by linarith [Nat.cast_nonneg (α:=ℝ) k]),?_⟩
    have ht : Tendsto (fun u:ℝ => u^2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).pow 2
    filter_upwards [ht.eventually z] with u hu
    simpa using hu
  obtain ⟨k,g,hg,hn,h⟩ := he.exists_eventuallyEq_pow_smul_nonzero_iff.mpr z
  have ht : Tendsto (fun u:ℝ => u^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).pow 2
  refine ⟨k,fun u => g (u^2),?_,Or.inl (by simpa using hn),?_⟩
  · exact ContinuousAt.comp' (f:=fun u:ℝ=>u^2) (g:=g) (x:=0) (by simpa using hg.continuousAt) (continuousAt_id.pow 2)
  filter_upwards [ht.eventually h, self_mem_nhdsWithin] with u hu hp
  change 0 < u at hp
  rw [hu,sub_zero,smul_eq_mul,Real.rpow_mul hp.le,Real.rpow_natCast, Real.rpow_two]

lemma scale {a b : ℝ} (hab : a < b) (g : ℝ → ℝ) (hg : ContinuousAt g 0) :
    Tendsto (fun u:ℝ => u^b * g u / u^a) (𝓝[>] 0) (𝓝 0) := by
  have hp : Tendsto (fun u:ℝ => u^(b-a)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (sub_pos.mpr hab).ne'] using
      ((Real.continuous_rpow_const (sub_nonneg.mpr hab.le)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  apply (show Tendsto (fun u:ℝ => u^(b-a) * g u) (𝓝[>] 0) (𝓝 0) by
    simpa using hp.mul (hg.tendsto.mono_left nhdsWithin_le_nhds)).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  change 0 < u at hu
  rw [Real.rpow_sub hu, div_mul_eq_mul_div]

lemma low {a b c L : ℝ} (hab : a < b) (hac : a < c)
    {f g : ℝ → ℝ} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (ht : Tendsto (fun u:ℝ => (u^a*f u + u^b*g u)/u^c) (𝓝[>] 0) (𝓝 L)) :
    f 0 = 0 := by
  have h := ht.mul (scale hac (fun _ => 1) continuousAt_const)
  have he : Tendsto (fun u:ℝ => f u + u^b*g u/u^a) (𝓝[>] 0) (𝓝 (L*0)) := by
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    change 0 < u at hu
    have ha := (Real.rpow_pos_of_pos hu a).ne'
    have hc := (Real.rpow_pos_of_pos hu c).ne'
    field_simp
  simpa using tendsto_nhds_unique ((hf.tendsto.mono_left nhdsWithin_le_nhds).add (scale hab g hg)) he

theorem analytic_gap {E F : ℝ → ℝ} {ν L : ℝ} (he : AnalyticAt ℝ E 0) (hf : AnalyticAt ℝ F 0)
    (hν : 0 < ν) (hn : ∀ n : ℕ, 2*ν ≠ (n:ℝ))
    (ht : Tendsto (fun u:ℝ => (E (u^2) + u^(2*ν)*F (u^2))/u^(4*ν)) (𝓝[>] 0) (𝓝 L)) :
    L = 0 := by
  obtain ⟨k,f,hf',fk,ek⟩ := lead E he (4*ν)
  obtain ⟨m,g,hg,gm,em⟩ := lead F hf (2*ν)
  let a := 2*(k:ℝ)
  let b := 2*ν+2*(m:ℝ)
  have h : Tendsto (fun u:ℝ => (u^a*f u + u^b*g u)/u^(4*ν)) (𝓝[>] 0) (𝓝 L) := by
    apply ht.congr'
    filter_upwards [ek, em, self_mem_nhdsWithin] with u e d hu
    change 0 < u at hu
    dsimp [a,b]
    rw [e,d,Real.rpow_add hu, ← mul_assoc (u^(2*ν))]
  have nab : a ≠ b := by
    intro eq
    unfold a b at eq
    have mk : m ≤ k := by exact_mod_cast (show (m:ℝ) ≤ k by linarith)
    apply hn (2*(k-m))
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub mk]
    linarith
  have na : a ≠ 4*ν := by unfold a; intro h'; exact hn k (by linarith)
  have nb : b ≠ 4*ν := by unfold b; intro h'; exact hn (2*m) (by push_cast; linarith)
  have big : 4*ν < a ∧ 4*ν < b := by
    rcases lt_or_gt_of_ne nab with ha|hb
    · rcases lt_or_gt_of_ne na with x|x
      · have z := low ha x hf' hg h
        exact False.elim ((fk.resolve_right (not_lt.mpr x.le)) z)
      exact ⟨x,x.trans ha⟩
    · rcases lt_or_gt_of_ne nb with x|x
      · have z := low hb x hg hf' (L:=L) (by simpa only [add_comm] using h)
        have y : ¬2*ν < 2*(m:ℝ) := by unfold b at x; linarith
        exact False.elim ((gm.resolve_right y) z)
      exact ⟨x.trans hb,x⟩
  simp_rw [add_div] at h
  simpa using tendsto_nhds_unique h ((scale big.1 f hf').add (scale big.2 g hg))
end Germs
open Filter Real Topology
namespace Germs
lemma log_sq_small {r : ℝ} (hr : 0 < r) :
    Tendsto (fun u : ℝ => log u ^ 2 * u ^ r) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_log_mul_rpow_nhdsGT_zero (half_pos hr)
  have h2 := h.mul h
  rw [zero_mul] at h2
  apply h2.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  change 0 < u at hu
  rw [show log u ^ 2 * u ^ r = log u ^ 2 * (u^(r/2) * u^(r/2)) by
    rw [← Real.rpow_add hu, add_halves]]
  ring

lemma log_edge {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun u : ℝ => u ^ r / log u) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun u : ℝ => u ^ r) (𝓝[>] 0) (𝓝 ((0:ℝ)^r)) :=
    (Real.continuous_rpow_const hr).continuousAt.continuousWithinAt
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using h.mul
    (tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero)
end Germs
open Filter Real Topology
namespace Germs
-- f dominates g log or vice versa, including equality of the powers.
lemma log_compare {a b c L : ℝ} {f g : ℝ → ℝ} (hf : ContinuousAt f 0)
    (hg : ContinuousAt g 0) (fa : f 0 ≠ 0 ∨ c < a) (gb : g 0 ≠ 0 ∨ c < b)
    (ht : Tendsto (fun u:ℝ => (u^a*f u + u^b*g u*log u)/(u^c*log u^2)) (𝓝[>] 0) (𝓝 L)) :
    L = 0 := by
  have hf' : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hf.continuousWithinAt
  have hg' : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := hg.continuousWithinAt
  have evt : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u ∧ log u ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with u hu h
    exact ⟨hu,(log_neg hu h).ne⟩
  have ha : c ≤ a ∧ c ≤ b := by
    rcases lt_or_ge a b with hab|hab
    · by_cases hac : c ≤ a
      · exact ⟨hac,hac.trans hab.le⟩
      have hh := ht.mul (log_sq_small (sub_pos.mpr (lt_of_not_ge hac)))
      have ht' := hf'.add ((tendsto_log_mul_rpow_nhdsGT_zero (sub_pos.mpr hab)).mul hg')
      have z : f 0 + 0*g 0 = L*0 := by
        apply tendsto_nhds_unique ht'
        apply hh.congr'
        filter_upwards [evt] with u hu
        try dsimp
        rw [Real.rpow_sub hu.1,Real.rpow_sub hu.1]
        field_simp [hu.2,(rpow_pos_of_pos hu.1 a).ne',(rpow_pos_of_pos hu.1 c).ne']
        <;> ring
      exact False.elim ((fa.resolve_right (not_lt.mpr (lt_of_not_ge hac).le)) (by simpa using z))
    · by_cases hbc : c ≤ b
      · exact ⟨hbc.trans hab,hbc⟩
      have hh := ht.mul (tendsto_log_mul_rpow_nhdsGT_zero (sub_pos.mpr (lt_of_not_ge hbc)))
      have ht' := ((log_edge (sub_nonneg.mpr hab)).mul hf').add hg'
      have z : 0*f 0 + g 0 = L*0 := by
        apply tendsto_nhds_unique ht'
        apply hh.congr'
        filter_upwards [evt] with u hu
        try dsimp
        rw [Real.rpow_sub hu.1,Real.rpow_sub hu.1]
        field_simp [hu.2,(rpow_pos_of_pos hu.1 b).ne',(rpow_pos_of_pos hu.1 c).ne']
        <;> ring
      exact False.elim ((gb.resolve_right (not_lt.mpr (lt_of_not_ge hbc).le)) (by simpa using z))
  have hz := log_edge (show (0:ℝ) ≤ 0 by rfl)
  have he := (((log_edge (sub_nonneg.mpr ha.1)).mul hz).mul hf').add
    ((log_edge (sub_nonneg.mpr ha.2)).mul hg')
  have z : L = 0*0*f 0 + 0*g 0 := by
    apply tendsto_nhds_unique ht
    apply he.congr'
    filter_upwards [evt] with u hu
    try dsimp
    rw [Real.rpow_zero,Real.rpow_sub hu.1,Real.rpow_sub hu.1]
    field_simp [hu.2,(rpow_pos_of_pos hu.1 c).ne']
    <;> ring
  simpa using z
end Germs
