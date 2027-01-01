import Square
import Mathlib.Topology.Order.MonotoneConvergence
namespace Katona
open Set MeasureTheory Filter
open scoped ENNReal Topology
variable {X : Type} [MeasurableSpace X] (μ : Measure X) (E : Set (X × X)) (α : ℝ)
theorem lamR_anti : Antitone (lamR μ E α) := by
  intro a b hab
  unfold lamR
  apply le_sInf
  rintro _ ⟨C,rfl⟩
  let D : Cover μ E b :=
    { I:=C.I
      cnt:=C.cnt
      A:=C.A
      B:=C.B
      ma:=C.ma
      mb:=C.mb
      sq:=C.sq
      small:=fun i => (C.small i).trans hab
      covers:=C.covers }
  exact sInf_le (show cost C α ∈ range (fun C : Cover μ E b => cost C α) from ⟨D,rfl⟩)
theorem lam_dyadic : lam μ E α = ⨆ n : ℕ, lamR μ E α ((1/2:ℝ≥0∞)^n) := by
  unfold lam
  apply le_antisymm
  · apply iSup_le
    intro ρ
    obtain ⟨n,hn⟩ := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (1/2:ℝ≥0∞) < 1 by norm_num)).eventually (gt_mem_nhds ρ.property) |>.exists
    exact (lamR_anti μ E α hn.le).trans (le_iSup (fun n : ℕ => lamR μ E α ((1/2:ℝ≥0∞)^n)) n)
  · apply iSup_le
    intro n
    exact le_iSup (fun ρ : {r : ℝ≥0∞ // 0<r} => lamR μ E α ρ)
      ⟨_,ENNReal.pow_pos (ENNReal.div_pos (by norm_num) (by simp)) n⟩
theorem lam_dyadic_limit :
    Tendsto (fun n : ℕ => lamR μ E α ((1/2:ℝ≥0∞)^n)) atTop (𝓝 (lam μ E α)) := by
  rw [lam_dyadic]
  apply tendsto_atTop_iSup
  intro i j hij
  apply lamR_anti
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add]
  calc
    _ ≤ (1/2:ℝ≥0∞)^i * 1 := by gcongr; exact pow_le_one₀ zero_le (by norm_num)
    _ = _ := mul_one _
end Katona
