import BarrierUpperMassRate
import BarrierResidueAdapter
open scoped BigOperators
namespace OSP.Erdos413

noncomputable def hitWeight (ε L : ℝ) (r : ℕ) :=
  if 0<r ∧ r≤numberLabels ε L then 1-(r:ℝ)/(ε*L) else 0

theorem hit_weight_total (ε L : ℝ) (p : ℕ) (hm : numberLabels ε L<p) :
    (∑ r ∈ Finset.range p, hitWeight ε L r) = laplaceSum ε L := by
  let m := numberLabels ε L
  let T := (Finset.range m).image Nat.succ
  have H (j : ℕ) : j∈T ↔ 0<j ∧ j≤m := by
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact ⟨Nat.succ_pos _,Nat.succ_le_of_lt (Finset.mem_range.mp hi)⟩
    · intro h
      refine Finset.mem_image.mpr ⟨j-1,Finset.mem_range.mpr (by omega),?_⟩
      omega
  have hsub : T ⊆ Finset.range p := fun j hj => Finset.mem_range.mpr ((H j).mp hj |>.2.trans_lt hm)
  rw [← Finset.sum_subset hsub]
  · unfold T laplaceSum
    rw [Finset.sum_image (fun a _ b _ h => Nat.succ.inj h)]
    apply Finset.sum_congr rfl
    intro i hi
    have H' := Finset.mem_range.mp hi
    exact if_pos ⟨Nat.succ_pos _,Nat.succ_le_of_lt H'⟩
  · intro j hj hjT
    exact if_neg (fun h => hjT ((H j).mpr h))

theorem hit_weight_bounds {ε L : ℝ} (hε : 0<ε) (hL : 0<L) (r : ℕ) :
    hitWeight ε L r ∈ Set.Icc (0:ℝ) 1 := by
  unfold hitWeight
  split
  · rename_i h
    have hc : (r:ℝ)≤ε*L := (Nat.cast_le.mpr h.2).trans (Nat.floor_le (by positivity))
    have hr := div_le_one_of_le₀ hc (mul_nonneg hε.le hL.le)
    exact ⟨sub_nonneg.mpr hr,sub_le_self _ (by positivity)⟩
  · simp

theorem hit_weight_matches_label (ε L : ℝ) (r : ℕ) :
    hitWeight ε L r =
    1-(residueLabel (numberLabels ε L) r).elim 1 (fun j => (((j.val+1:ℕ):ℝ)/(ε*L))) := by
  unfold hitWeight residueLabel
  split
  · rename_i H
    simp only [Option.elim_some]
    have HH : r-1+1=r := by omega
    rw [HH]
  · rename_i H
    simp

theorem upper_rpow_relaxation {ε L : ℝ} (hε : 0<ε) (hL : 0<L) (x : ℕ)
    (h : L=scaleL x) :
    upperLaplaceWeight ε x ≤
    ∏ i ∈ Finset.range (numberLabels ε L), (((i+1:ℕ):ℝ)/(ε*L)) ^ labelCount ε i := by
  subst L
  unfold upperLaplaceWeight
  apply Finset.prod_le_prod
  · intro i hi
    exact Real.rpow_nonneg (by positivity) _
  · intro i hi
    rw [← Real.rpow_natCast]
    have ht : (((i+1:ℕ):ℝ)) ≤ numberLabels ε (scaleL x) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    have hh := ht.trans (Nat.floor_le (show 0≤ε*scaleL x by positivity))
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity)
      (div_le_one_of_le₀ hh (by positivity)) (Nat.floor_le (by positivity))

#print axioms hit_weight_total
#print axioms upper_rpow_relaxation
end OSP.Erdos413
