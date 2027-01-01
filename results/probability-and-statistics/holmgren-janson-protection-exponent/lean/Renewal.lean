import BirthBounds
import Iterate
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace HJ
def sumTime {Ω : Type*} (X : ℕ→Ω→ℝ×ℝ) (j : ℕ) (a : Ω) : ℝ :=
  ∑ i∈range j,(X i a).1
def covered {Ω : Type*} (X : ℕ→Ω→ℝ×ℝ) (t : ℝ) : Set Ω :=
  {a | ∃ j, sumTime X j a≤t ∧ t<sumTime X j a+(X j a).2}

-- Precisely stated general classical inputs. The first is the marked
-- renewal-reward consequence of the key renewal theorem (Durrett 5e
-- Thm 2.6.12/Lemma 2.6.13); the second is the lower-tail consequence
-- of the strong law (Durrett Thm 2.4.1).
-- Neither is specialized to search trees or assumes a shallow-leaf event.
structure RenewalInput {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) : Prop where
  marked_limit :
    ∀ (X : ℕ→Ω→ℝ×ℝ) (Y : Ω→ℝ×ℝ), IidRect μ X Y →
      (∀ j, Measurable (X j)) → Measurable Y →
      (∀ j a, 0<(X j a).2 ∧ (X j a).2≤(X j a).1) →
      Integrable (fun a => (Y a).1) μ →
      Integrable (fun a => (Y a).2) μ →
      (∀ x : ℝ, μ.real {a | (Y a).1=x}=0) →
      0<(∫ a,(Y a).1 ∂μ) →
      Tendsto (fun t : ℝ => μ.real (covered X t)) atTop
        (𝓝 ((∫ a,(Y a).2 ∂μ)/(∫ a,(Y a).1 ∂μ)))
  sum_lower_tail :
    ∀ (X : ℕ→Ω→ℝ×ℝ) (Y : Ω→ℝ×ℝ), IidRect μ X Y →
      (∀ j, Measurable (X j)) → Measurable Y →
      Integrable (fun a => (Y a).1) μ →
      ∀ b : ℝ, b<(∫ a,(Y a).1 ∂μ) →
        Tendsto (fun n : ℕ => μ.real {a | sumTime X n a≤b*(n:ℝ)}) atTop (𝓝 0)

def q {m} (μ : Measure (Sample m)) (k : ℕ) (t : ℝ) : ℝ :=
  μ.real {a | Protected a k t}
lemma q_nonneg {m} (μ : Measure (Sample m)) (k : ℕ) (t : ℝ) : 0≤q μ k t := measureReal_nonneg
lemma q_le_one {m} (μ : Measure (Sample m)) [IsProbabilityMeasure μ] (k : ℕ) (t : ℝ) :
    q μ k t≤1 := (measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)).trans_eq (by simp)

lemma q_joint_meas {m} (k : ℕ) : MeasurableSet {p : ℝ×Sample m | Protected p.2 k p.1} := by
  unfold Protected
  rw [Set.setOf_forall]
  refine MeasurableSet.iInter fun w => ?_
  by_cases hw : w.length<k
  · have H : MeasurableSet {p : ℝ×Sample m | Leaf p.2 w p.1} := by
      unfold Leaf
      change MeasurableSet ({p : ℝ×Sample m | birth p.2 w≤p.1} ∩
        {p : ℝ×Sample m | ∀ i : Fin m, p.1<birth p.2 (w++[i])})
      apply (measurableSet_le ((birth_meas w).comp measurable_snd) measurable_fst).inter
      rw [Set.setOf_forall]
      exact MeasurableSet.iInter fun i => measurableSet_lt measurable_fst ((birth_meas (w++[i])).comp measurable_snd)
    simpa only [hw,true_implies,Set.compl_setOf] using H.compl
  · simp [hw]
lemma q_meas {m} (μ : Measure (Sample m)) [IsProbabilityMeasure μ] (k : ℕ) : Measurable (q μ k) :=
  ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left (ν:=μ) (q_joint_meas (m:=m) k))
lemma q_add_bad {m} (μ : Measure (Sample m)) [IsProbabilityMeasure μ] (k : ℕ) (t : ℝ) :
    q μ k t+μ.real {a | ¬Protected a k t}=1 := by
  exact (measureReal_add_measureReal_compl (μ:=μ) (protected_meas k t)).trans (by simp)

lemma root_gap {m} {μ : Measure (Sample m)} [IsProbabilityMeasure μ]
    (facts : BirthFacts μ) {k : ℕ} (hk : 0<k) {t : ℝ} (ht : 0≤t) :
    q μ k t≤1-Real.exp (-((m:ℝ)*t)) := by
  let S := {a : Sample m | ∀ i : Fin m, t<(a [] i : ℝ)}
  have H : S⊆{a | ¬Protected a k t} := by
    intro a ha HP
    apply HP [] (by simpa using hk)
    refine ⟨by simpa using ht,fun i => ?_⟩
    simpa [birth_cons] using ha i
  have H1 := (root_survival facts ht).trans (measureReal_mono H (measure_ne_top μ _))
  linarith [q_add_bad μ k t]

lemma time_sum_eq {m} (hm : 0<m) (r j : ℕ) (a : Sample m) :
    sumTime (block hm r) j a=time hm r j a := (time_sum hm r j a).symm

lemma window_choose {c b : ℝ} (hc : 0<c) {r : ℕ} (hr : 0<r) (hcb : c*(r:ℝ)<b) :
    ∃ J : ℕ, ∀ k≥r*J, c*(k:ℝ)≤b*((k/r:ℕ):ℝ) := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (c*(r:ℝ)/(b-c*(r:ℝ)))
  have hJ' := (div_lt_iff₀ (sub_pos.mpr hcb)).mp hJ
  refine ⟨J, fun k hk => ?_⟩
  let n:=k/r
  have hn : J≤n := (Nat.le_div_iff_mul_le hr).2 (by simpa [mul_comm] using hk)
  have hn' : (J:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have H₁ := mul_le_mul_of_nonneg_right hn' (sub_nonneg.mpr hcb.le)
  have H₂ : c*(r:ℝ)≤(n:ℝ)*(b-c*(r:ℝ)) := hJ'.le.trans H₁
  have H₃ : k<r*(n+1) := by
    rw [Nat.mul_succ]
    have H := Nat.mod_add_div k r
    have H' := Nat.mod_lt k hr
    dsimp [n]
    omega
  have H₄ : (k:ℝ)≤(r:ℝ)*((n:ℝ)+1) := by exact_mod_cast H₃.le
  nlinarith only [H₂,mul_le_mul_of_nonneg_left H₄ hc.le]

lemma covered_subset {m} (hm : 0<m) {r k : ℕ} (hr : 0<r) (t z : ℝ) (htz : t≤z) :
    covered (block hm r) t ⊆ {a | ¬Protected a k t} ∪ {a | time hm r (k/r) a≤z} := by
  intro a ha
  obtain ⟨j,hj,hj'⟩ := ha
  rw [time_sum_eq] at hj hj'
  by_cases h : j<k/r
  · left
    intro HP
    have H₁ : j*r<(k/r)*r := Nat.mul_lt_mul_of_pos_right h hr
    have H₂ : (k/r)*r≤k := Nat.div_mul_le_self _ _
    apply HP (selected hm r a j) (by rw [selected_len]; exact H₁.trans_le H₂)
    exact marked_leaf a (selected hm r a j) t hj hj'
  · right
    exact (time_mono hm hr a (le_of_not_gt h)).trans (hj.trans htz)

-- The novel, uniform shallow-leaf obstruction. Only generic renewal/LLN facts
-- and HJ's prior saturation speed enter; the event comparison is proved above.
theorem uniform_gap {m} {μ : Measure (Sample m)} [IsProbabilityMeasure μ]
    (facts : BirthFacts μ) (rn : RenewalInput μ) (hm : 0<m)
    {v c : ℝ} (sat : SaturationLaw hm μ v) (hc : 0<c) (hcv : c<v) :
    ∃ β : ℝ, 0≤β ∧ β<1 ∧ Band (q μ) c β := by
  obtain ⟨r,hr,hmean⟩ := mean_block_exists facts hm sat hc hcv
  let L := ∫ a,M hm r a ∂μ
  let D := ∫ a,mark a ∂μ
  have hmean' : c*(r:ℝ)<L := hmean
  have hL : 0<L := lt_trans (by positivity) hmean'
  have hD : 0<D := mark_mean_pos
  let ρ := D/L
  have hρ : 0<ρ := div_pos hD hL
  have hiid := block_iid facts.product hm hr
  have hcov := rn.marked_limit (block hm r) (fun a => (M hm r a,mark a))
    hiid (block_meas hm r) (pair_meas hm r) (fun j a => block_order hm hr a)
    (M_integrable facts hm r) mark_integrable (M_atomless facts hm hr) hL
  change Tendsto (fun t : ℝ => μ.real (covered (block hm r) t)) atTop (𝓝 ρ) at hcov
  obtain ⟨T0,hT0⟩ := eventually_atTop.mp (hcov.eventually (Ioi_mem_nhds (show ρ/2<ρ by linarith)))
  let T := max 0 T0
  let b := (c*(r:ℝ)+L)/2
  have hb : c*(r:ℝ)<b := by dsimp [b]; linarith
  have hbL : b<L := by dsimp [b]; linarith
  obtain ⟨J,hJ⟩ := window_choose hc hr hb
  have htail := rn.sum_lower_tail (block hm r) (fun a => (M hm r a,mark a))
    hiid (block_meas hm r) (pair_meas hm r) (M_integrable facts hm r) b hbL
  obtain ⟨J0,hJ0⟩ := eventually_atTop.mp (htail.eventually (Iio_mem_nhds (show 0<ρ/4 by positivity)))
  let δ := min (ρ/4) (min (Real.exp (-((m:ℝ)*T))) (1/2))
  have hδ : 0<δ := lt_min (by positivity) (lt_min (Real.exp_pos _) (by norm_num))
  have hδ1 : δ≤1/2 := (min_le_right ..).trans (min_le_right ..)
  have hδρ : δ≤ρ/4 := min_le_left ..
  have hδT : δ≤Real.exp (-((m:ℝ)*T)) := (min_le_right ..).trans (min_le_left ..)
  let K := r*(max 1 (max J J0))
  refine ⟨1-δ,by linarith,by linarith, K, ?_⟩
  intro k hk t ht htk
  have hN : max 1 (max J J0)≤k/r :=
    (Nat.le_div_iff_mul_le hr).2 (by simpa [K,mul_comm] using hk)
  have hkpos : 0<k := by
    have H : 1≤k/r := (le_max_left ..).trans hN
    have H' := Nat.div_le_self k r
    omega
  by_cases hsmall : t≤T
  · have H := root_gap facts hkpos ht
    have H' : Real.exp (-((m:ℝ)*T))≤Real.exp (-((m:ℝ)*t)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hsmall (by positivity)))
    linarith [hδT.trans H']
  · have hJ' : r*J≤k := by
      apply le_trans _ hk
      apply Nat.mul_le_mul_left
      omega
    have hw := hJ k hJ'
    have hJ0' : J0≤k/r := by omega
    have htail' := hJ0 (k/r) hJ0'
    change μ.real {a | sumTime (block hm r) (k/r) a≤b*((k/r:ℕ):ℝ)}<ρ/4 at htail'
    have hTailSubset : {a | time hm r (k/r) a≤c*(k:ℝ)} ⊆
        {a | sumTime (block hm r) (k/r) a≤b*((k/r:ℕ):ℝ)} := by
      intro a ha
      rw [Set.mem_setOf_eq,time_sum_eq]
      exact ha.trans hw
    have hbadTail := (measureReal_mono hTailSubset (measure_ne_top μ _)).trans (le_of_lt htail')
    have hcover := hT0 t ((le_max_right ..).trans (le_of_not_ge hsmall))
    change ρ/2<μ.real (covered (block hm r) t) at hcover
    have H := (measureReal_mono (covered_subset hm (k:=k) hr t (c*(k:ℝ)) htk) (measure_ne_top μ _)).trans
      (measureReal_union_le _ _)
    linarith [q_add_bad μ k t,hδρ]
end HJ
