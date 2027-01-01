import Failure
import Consistency
import Endpoint
import TableWeight
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace SP
noncomputable section
lemma test_weight_congr {n : ℕ} (x : ℕ→ℝ) {w w' : ℕ→ℝ}
    (h : ∀ j, 1 < j → j < n → w j = w' j) : test n x w = test n x w' := by
  unfold test
  apply Finset.sup'_congr (Tne n) rfl
  rintro ⟨i,j,k⟩ hp
  have hk := ((Tmem n i j k).1 hp).2.2
  by_cases H : valid x (i,j,k)
  · rw [tiedVal,if_pos H,tiedVal,if_pos H]
    change 0 < i ∧ i < j ∧ j < k ∧ x i < x j ∧ x j < x k at H
    try dsimp only
    rw [h j (by omega) (by omega)]
  · simp [tiedVal,H]

def clamp (u : ℝ) := max 0 (min 1 u)
def extendW (w : ℝ→ℝ) := w ∘ clamp
lemma clamp_mem (u : ℝ) : clamp u∈Icc (0:ℝ) 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
lemma clamp_eq {u : ℝ} (h : u∈Icc (0:ℝ) 1) : clamp u = u := by unfold clamp; rw [min_eq_right h.2,max_eq_right h.1]
lemma extendW_cont {w : ℝ→ℝ} (hw : ContinuousOn w (Icc 0 1)) : Continuous (extendW w) :=
  hw.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) clamp_mem
lemma extendW_eq {w : ℝ→ℝ} {u : ℝ} (hu : u∈Icc (0:ℝ) 1) : extendW w u = w u := by change w (clamp u) = w u; rw [clamp_eq hu]
lemma extend_stat (w : ℝ→ℝ) (n : ℕ) (v : Fin n→ℝ) :
    sampleTest n (weightOf (extendW w) n) v = sampleTest n (weightOf w n) v := by
  apply test_weight_congr
  intro j hj hjn
  apply extendW_eq
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact ⟨by positivity, (div_le_one hn).2 (by exact_mod_cast hjn.le)⟩
lemma extend_cut (w : ℝ→ℝ) {α : ℝ} {c : ℕ→ℝ} (hc : CutValid (weightOf w) α c) :
    CutValid (weightOf (extendW w)) α c := by
  intro n hn
  apply (hc n hn).congr'
  exact Eventually.of_forall fun p => by
    unfold sampleCut
    have he : sampleTest n (weightOf (extendW w) n) = sampleTest n (weightOf w n) := funext (extend_stat w n)
    rw [he]
lemma extend_reject (w : ℝ→ℝ) (P : Measure ℝ) (c : ℕ→ℝ) :
    rejection P (weightOf (extendW w)) c = rejection P (weightOf w) c := by
  funext n
  unfold rejection
  rw [show sampleTest n (weightOf (extendW w) n) = sampleTest n (weightOf w n) from funext (extend_stat w n)]

def allContinuousConsistent (w : ℝ→ℝ) (c : ℕ→ℝ) : Prop :=
  ∀ (P : Measure ℝ) [IsProbabilityMeasure P], P (Iio 0) = 0 → Continuous (cdf P) →
    badCDF P → Tendsto (rejection P (weightOf w) c) atTop (𝓝 1)

theorem weighted_classification (hS : SpacingInput) (w : ℝ→ℝ) {α : ℝ} {c : ℕ→ℝ}
    (hc : CutValid (weightOf w) α c) (ha : 0 < α) (hs : α < 1)
    (hw : ContinuousOn w (Icc 0 1))
    (hn : ∀ u∈Icc (0:ℝ) 1, 0 ≤ w u)
    (hp : ∀ u∈Ioc (0:ℝ) 1, 0 < w u) :
    allContinuousConsistent w c ↔ w 0 = 0 := by
  constructor
  · intro h
    by_contra H
    have hz : 0 < w 0 := lt_of_le_of_ne (hn 0 (by simp)) (Ne.symm H)
    obtain ⟨m,M,hm,hM⟩ := positive_endpoint_bounds w hw hz hp
    have M0 : 0 ≤ M := (hn 0 (by simp)).trans (hM 0 (by simp)).2
    have B : ∀ n j : ℕ, 1 < j → j < n → m ≤ weightOf w n j ∧ weightOf w n j ≤ M := by
      intro n j hj hjn
      have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
      exact hM _ ⟨by positivity,(div_le_one hn).2 (by exact_mod_cast hjn.le)⟩
    obtain ⟨P,hP,hac,hcompact,hcont,hbad,b,hb,hf⟩ := failure_result hS hc ha hs hm M0 B
    letI : IsProbabilityMeasure P := hP
    have hsub : Iio (0:ℝ) ⊆ (Icc 0 1)ᶜ := by
      intro x hx
      exact fun h => not_lt_of_ge h.1 hx
    have hsupp : P (Iio 0) = 0 := measure_mono_null hsub hcompact
    have Hlim := h P hsupp hcont hbad
    exact hb.not_ge (le_of_tendsto Hlim hf)
  · intro h0 P hP hsupp hcont hbad
    let W := extendW w
    have HW : Continuous W := extendW_cont hw
    have hm : ∃ M, ∀ u∈Icc (0:ℝ) 1, w u ≤ M := by
      obtain ⟨b,hb,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,by simp⟩ hw
      exact ⟨w b, fun u hu => hmax hu⟩
    obtain ⟨M,hM⟩ := hm
    have M0 : 0 ≤ M := (hn 0 (by simp)).trans (hM 0 (by simp))
    have HWb : ∀ u∈Icc (0:ℝ) 1, 0 ≤ W u ∧ W u ≤ M := by
      intro u hu; unfold W; rw [extendW_eq hu]; exact ⟨hn _ hu,hM _ hu⟩
    have HW0 : W 0 = 0 := (extendW_eq (w:=w) (u:=0) (by simp)).trans h0
    have HWpos : ∀ u∈Ioo (0:ℝ) 1, 0 < W u := by
      intro u hu; unfold W; rw [extendW_eq ⟨hu.1.le,hu.2.le⟩]; exact hp u ⟨hu.1,hu.2.le⟩
    have Hcut := cutoff_zero hS (extend_cut w hc) ha hs M0 HWb HW.continuousAt HW0
    have H := consistency hS P hcont hbad HW HWpos Hcut
    unfold W at H; rw [extend_reject w P c] at H
    exact H

theorem table2_consistency (hS : SpacingInput) {α : ℝ} {c : ℕ→ℝ}
    (hc : CutValid (weightOf tableW) α c) (ha : 0 < α) (hs : α < 1) :
    allContinuousConsistent tableW c :=
  (weighted_classification hS tableW hc ha hs tableW_cont.continuousOn
    (fun u _ => tableW_nonneg u) (fun u hu => tableW_pos hu.1)).2 tableW_zero

end
end SP
