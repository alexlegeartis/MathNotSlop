import Corner
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

open Finset BigOperators
namespace Layered

variable {s : ℕ} (n : Fin s → ℕ) (hn : ∀ j, 0 < n j)

def intervalCondition : Prop :=
  ∀ I : Finset (Fin s), I.Nonempty → I ≠ univ → Consecutive I →
    (gapCount n I : ℝ) * Real.log (gapCount n I) * total n ≤
      (count n : ℝ) * Real.log (count n) * ∑ j ∈ I, (n j : ℝ)

noncomputable def kappa : ℝ := Real.log (count n) / total n

theorem count_pos : (0 : ℝ) < count n := by unfold count; positivity

include hn in
theorem total_pos (hs : 0 < s) : (0 : ℝ) < total n := by
  unfold total
  haveI : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  exact_mod_cast sum_pos (fun j _ => hn j) univ_nonempty

theorem gapCount_pos (I : Finset (Fin s)) : (0 : ℝ) < gapCount n I := by unfold gapCount; positivity

include hn in
theorem whole_criterion (hs : 0 < s) (S : Finset (Fin s)) :
    kappa n * (whole n S).card ≤ entropy n (uniform (Code n)) (whole n S) ↔
      (∑ d ∈ boundaries S, (gapCount n (gap S d) : ℝ) * Real.log (gapCount n (gap S d))) ≤
      (count n : ℝ) * kappa n * ∑ d ∈ boundaries S, ∑ j ∈ gap S d, (n j : ℝ) := by
  classical
  have ht := total_pos n hn hs
  have hm := count_pos n
  have hsizes := sum_gap_sizes n S
  have hle : ∑ j ∈ S, n j ≤ total n := by
    unfold total
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have he : (∑ d ∈ boundaries S, ∑ j ∈ gap S d, (n j : ℝ)) =
      (total n : ℝ) - (∑ j ∈ S, n j : ℕ) := by
    have hh : ((∑ d ∈ boundaries S, ∑ j ∈ gap S d, n j : ℕ) : ℝ) =
        (total n : ℝ) - (∑ j ∈ S,n j : ℕ) := by rw [hsizes,Nat.cast_sub hle]
    push_cast at hh ⊢
    exact hh
  rw [card_whole,entropy_whole_uniform n hn,he]
  have hk : kappa n * total n = Real.log (count n) := by
    unfold kappa; field_simp
  rw [le_sub_iff_add_le,← hk]
  constructor
  · intro h
    have h' : (∑ d ∈ boundaries S, (gapCount n (gap S d) : ℝ) * Real.log (gapCount n (gap S d))) / count n
        ≤ kappa n * (total n - (∑ j ∈ S,n j : ℕ)) := by linarith [mul_sub (kappa n) (total n : ℝ) (∑ j ∈ S,n j : ℕ)]
    have h'' := (div_le_iff₀ hm).mp h'
    exact h''.trans_eq (by ring)
  · intro h
    have h' : (∑ d ∈ boundaries S, (gapCount n (gap S d) : ℝ) * Real.log (gapCount n (gap S d))) / count n
        ≤ kappa n * (total n - (∑ j ∈ S,n j : ℕ)) := by
      apply (div_le_iff₀ hm).mpr
      exact h.trans_eq (by ring)
    linarith [mul_sub (kappa n) (total n : ℝ) (∑ j ∈ S,n j : ℕ)]

include hn in
theorem uniform_interval_iff (hs : 0 < s) (submod : ShannonSubmodular n) :
    UniformBalanced n ↔ intervalCondition n := by
  classical
  have ht := total_pos n hn hs
  constructor
  · intro h I hI hIp hC
    let S := (univ : Finset (Fin s)) \ I
    obtain ⟨d,hd,hgap⟩ := gap_of_complement I hI hC
    have hh := h (whole n S)
    have hwhole : kappa n * (whole n S).card ≤ entropy n (uniform (Code n)) (whole n S) := by
      unfold kappa
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ ht).mpr
      simpa only [mul_comm] using hh
    have hcond := (whole_criterion n hn hs S).mp hwhole
    have hsum : ∑ e ∈ boundaries S, (gapCount n (gap S e) : ℝ) * Real.log (gapCount n (gap S e)) =
        (gapCount n I : ℝ) * Real.log (gapCount n I) := by
      rw [← hgap]
      apply sum_eq_single d
      · intro e he hne
        have hdj := gaps_disjoint S hd he (Ne.symm hne)
        have hE : gap S e = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro j hj
          have hmem := gap_omitted S e hj
          have hI' : j ∈ I := by simpa [S] using hmem
          rw [← hgap] at hI'
          exact disjoint_left.mp hdj hI' hj
        simp [hE,gapCount]
      · intro hnot
        exact (hnot hd).elim
    have hsize : ∑ e ∈ boundaries S, ∑ j ∈ gap S e, (n j : ℝ) =
        ∑ j ∈ I, (n j : ℝ) := by
      rw [← sum_biUnion (gaps_disjoint S),gaps_cover]
      simp [S]
    rw [hsum,hsize] at hcond
    have hmul := mul_le_mul_of_nonneg_right hcond ht.le
    have hk : kappa n * total n = Real.log (count n) := by unfold kappa; field_simp
    calc
      _ ≤ ((count n : ℝ) * kappa n * ∑ j ∈ I, (n j : ℝ)) * total n := hmul
      _ = _ := by rw [← hk]; ring
  · intro h Q
    have hwhole (S : Finset (Fin s)) :
        kappa n * (whole n S).card ≤ entropy n (uniform (Code n)) (whole n S) := by
      by_cases hS : S.Nonempty
      · apply (whole_criterion n hn hs S).mpr
        rw [mul_sum]
        apply sum_le_sum
        intro d hd
        by_cases hgap : (gap S d).Nonempty
        · have hnot : gap S d ≠ univ := by
            obtain ⟨j,hj⟩ := hS
            intro e
            have he' : j ∈ gap S d := e ▸ mem_univ j
            exact (mem_sdiff.mp (gap_omitted S d he')).2 hj
          have hc := h (gap S d) hgap hnot (gap_consecutive S d)
          have hh := (le_div_iff₀ ht).mpr hc
          convert hh using 1
          unfold kappa
          field_simp
        · have he := not_nonempty_iff_eq_empty.mp hgap
          simp [he,gapCount]
      · have he := not_nonempty_iff_eq_empty.mp hS
        have hW : whole n S = ∅ := by simp [whole,he]
        simp [hW,entropy_empty]
    obtain ⟨S,hS⟩ := corner_minimum n (uniform (Code n)) (uniform_invariant n) submod (kappa n)
    have hc := hS Q
    dsimp [objective] at hc
    have hh := hwhole S
    have hhQ : kappa n * Q.card ≤ entropy n (uniform (Code n)) Q := by linarith
    unfold kappa at hhQ
    rw [div_mul_eq_mul_div] at hhQ
    have hh' := (div_le_iff₀ ht).mp hhQ
    simpa only [mul_comm] using hh'

theorem equal_layer_interval (s t : ℕ) (hs : 0 < s) (ht : 0 < t) :
    intervalCondition (fun _ : Fin s => t) := by
  classical
  intro I hI hIp hC
  let L : ℝ := (2:ℝ)^t - 1
  have hL : 0 ≤ L := sub_nonneg.mpr (one_le_pow₀ (by norm_num) : (1:ℝ) ≤ 2^t)
  have hi : (I.card : ℝ) ≤ s := by exact_mod_cast (show I.card ≤ s by simpa using card_le_univ I)
  have hsn : (0 : ℝ) < s := by exact_mod_cast hs
  have hM : (gapCount (fun _ : Fin s => t) I : ℝ) = 1 + I.card * L := by
    simp [gapCount,L,Nat.cast_sub (one_le_pow₀ (by norm_num) : 1 ≤ (2:ℕ)^t)]
  have hT : (count (fun _ : Fin s => t) : ℝ) = 1 + s * L := by
    simp [count,L,Nat.cast_sub (one_le_pow₀ (by norm_num) : 1 ≤ (2:ℕ)^t)]
  have hTot : (total (fun _ : Fin s => t) : ℝ) = s * t := by simp [total]
  rw [hM,hT,hTot,sum_const,nsmul_eq_mul]
  let a : ℝ := I.card / s
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha' : a ≤ 1 := (div_le_one hsn).mpr hi
  have hsum : a + (1-a) = 1 := by ring
  have harg : a * (1 + s*L) + (1-a)*1 = 1 + I.card*L := by
    dsimp [a]; field_simp; ring
  have hc := Real.convexOn_mul_log.2
    (show 1 + (s:ℝ)*L ∈ Set.Ici (0:ℝ) by simp; positivity)
    (show (1:ℝ) ∈ Set.Ici (0:ℝ) by norm_num) ha (sub_nonneg.mpr ha') hsum
  simp only [smul_eq_mul] at hc
  rw [harg] at hc
  simp only [Real.log_one,mul_zero,smul_eq_mul,add_zero] at hc
  have hm := mul_le_mul_of_nonneg_right hc (show 0 ≤ (s:ℝ)*t by positivity)
  have he : a * ((1+(s:ℝ)*L)*Real.log (1+s*L)) * ((s:ℝ)*t) =
      (1+s*L)*Real.log (1+s*L) * (I.card * (t:ℝ)) := by dsimp [a]; field_simp <;> ring
  rw [he] at hm
  exact hm

theorem equal_layer_balanced (s t : ℕ) (hs : 0 < s) (ht : 0 < t)
    (submod : ShannonSubmodular (fun _ : Fin s => t)) :
    UniformBalanced (fun _ : Fin s => t) :=
  (uniform_interval_iff _ (fun _ => ht) hs submod).2 (equal_layer_interval s t hs ht)

end Layered

