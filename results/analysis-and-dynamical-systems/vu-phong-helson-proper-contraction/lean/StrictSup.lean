import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max
open Filter Set
namespace HelsonAux
lemma attained {f : ℤ → ℝ} (hf : Tendsto f cofinite (nhds 0))
    {i : ℤ} (hi : 0 < f i) : ∃ k, (∀ j, f j ≤ f k) ∧ 0 < f k := by
  classical
  have he : ∀ᶠ j in cofinite, f j < f i := hf.eventually (gt_mem_nhds hi)
  have hs : {j | ¬ f j < f i}.Finite := he
  let s := hs.toFinset
  have hmem (j : ℤ) : j ∈ s ↔ ¬ f j < f i := hs.mem_toFinset
  have hsi := (hmem i).mpr (lt_irrefl _)
  obtain ⟨k,hk,hmax⟩ := s.exists_max_image f ⟨i,hsi⟩
  refine ⟨k,?_,hi.trans_le (hmax i hsi)⟩
  intro j
  by_cases hj : f j < f i
  · exact hj.le.trans (hmax i hsi)
  · exact hmax j ((hmem j).mpr hj)
lemma strict_weight_shift (a : ℤ → ℝ) (d : ℤ → ℂ) (ha : StrictMono a) (hp : ∀ n, 0 < a n)
    (h0 : Tendsto (fun n => a (n-1)*‖d n‖) cofinite (nhds 0))
    (hb : BddAbove (range (fun n => a n*‖d n‖))) (hd : ∃ n, d n ≠ 0) :
    (⨆ n, a (n-1)*‖d n‖) < ⨆ n, a n*‖d n‖ := by
  obtain ⟨i,hi⟩ := hd
  obtain ⟨k,hk,hpos⟩ := attained h0 (i:=i) (mul_pos (hp _) (norm_pos_iff.mpr hi))
  have hk0 : d k ≠ 0 := by intro h; simp [h] at hpos
  exact lt_of_le_of_lt (ciSup_le hk) (lt_of_lt_of_le
    (mul_lt_mul_of_pos_right (ha (sub_lt_self k one_pos)) (norm_pos_iff.mpr hk0))
    (le_ciSup hb k))
end HelsonAux
