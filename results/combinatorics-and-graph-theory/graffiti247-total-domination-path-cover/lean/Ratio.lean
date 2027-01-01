import Theorems
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
open Filter
open scoped Topology
namespace Graffiti247
noncomputable section

/-- The actual ratio of the two graph invariants along the first family.
The arbitrary values before k=4 are immaterial to the limit. -/
def firstRatio (k:ℕ) : ℝ := if h:4≤k then (gamma (firstGraph k h):ℝ)/(pnum (firstGraph k h):ℝ) else 0
lemma firstRatio_eq {k:ℕ} (hk:4≤k) : firstRatio k=((k:ℝ)+1)/((k:ℝ)-1) := by
  obtain ⟨_,_,_,ha,hp⟩:=first_family k hk
  rw [firstRatio,dif_pos hk,ha,hp,Nat.cast_add,Nat.cast_sub (by omega:1≤k)]
  simp

/-- Exactly the note's original asymptotic ratio, for actual graph minima. -/
theorem first_ratio_limit : Tendsto firstRatio atTop (𝓝 1) := by
  have hd:Tendsto (fun k:ℕ=>(k:ℝ)-1) atTop atTop:=by
    simpa [sub_eq_add_neg] using (tendsto_atTop_add_const_right atTop (-1:ℝ) (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hi:Tendsto (fun k:ℕ=>((k:ℝ)-1)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hd
  have H:Tendsto (fun k:ℕ=>1+2/((k:ℝ)-1)) atTop (𝓝 (1:ℝ)):=by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_const_nhds (x:=(2:ℝ))).mul hi)
  apply H.congr'
  filter_upwards [eventually_ge_atTop (4:ℕ)] with k hk
  rw [firstRatio_eq hk]
  have h:(k:ℝ)-1≠0:=by
    have hk':(4:ℝ)≤k:=by exact_mod_cast hk
    linarith
  field_simp
  ring
end
end Graffiti247
