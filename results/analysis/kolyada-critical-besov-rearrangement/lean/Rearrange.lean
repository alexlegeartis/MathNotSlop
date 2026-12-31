import Levels
open MeasureTheory Set Finset Filter
open scoped ENNReal NNReal BigOperators Topology
namespace Kolyada
noncomputable section

def dist (g : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  volume (Icc 0 1 ∩ {x | t < |g x|})

def rearr (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  if 0 < s then sInf {y | 0 < y ∧ dist g y < ENNReal.ofReal s} else 2

theorem dist_antitone (g : ℝ → ℝ) : Antitone (dist g) := by
  intro t u hu
  unfold dist
  exact measure_mono (fun x hx => ⟨hx.1,hu.trans_lt hx.2⟩)

theorem dist_f_exact {j : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ eps j) :
    dist f (middle j+slope j*δ) = ENNReal.ofReal (c j-δ) := by
  have he : c j-δ < 1 := by linarith [(local_inside j).2,start_lt (j+1),eps_pos j]
  have hs : 0 < c j-δ := by linarith [(local_inside j).1]
  unfold dist
  have heq : Icc (0:ℝ) 1 ∩ {x | middle j+slope j*δ < |f x|} = Ico 0 (c j-δ) := by
    ext x
    simp only [mem_inter_iff,Set.mem_Icc,mem_setOf_eq,Set.mem_Ico,abs_of_pos (f_pos x),superlevel_exact hδ0 hδ]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1,(h.2.trans he).le⟩,h.2⟩
  rw [heq,Real.volume_Ico,sub_zero]

theorem dist_middle (j : ℕ) : dist f (middle j) = ENNReal.ofReal (c j) := by
  simpa using dist_f_exact (j:=j) (δ:=0) le_rfl (eps_pos j).le

theorem dist_below_middle {j : ℕ} {t : ℝ} (ht : t < middle j) :
    ENNReal.ofReal (c j+3*r j) ≤ dist f t := by
  let A := Ico (0:ℝ) (c j)
  let B := Icc (start j+12*r j) (start j+15*r j)
  have hc : c j < 1 := by linarith [(local_inside j).2,start_lt (j+1),eps_pos j]
  have hB : start j+15*r j < 1 := by
    have H := start_lt (j+1)
    rw [start_succ] at H
    linarith [r_pos j]
  have hAB : Disjoint A B := by
    refine Set.disjoint_left.mpr ?_
    intro x hA hB
    change 0 ≤ x ∧ x < c j at hA
    change start j+12*r j ≤ x ∧ x ≤ start j+15*r j at hB
    have hh := r_pos j
    unfold c at hA
    linarith [hA.2,hB.1]
  have hvol : volume (A ∪ B) = ENNReal.ofReal (c j+3*r j) := by
    rw [measure_union hAB measurableSet_Icc]
    unfold A B
    rw [Real.volume_Ico,Real.volume_Icc,sub_zero,show start j+15*r j-(start j+12*r j)=3*r j by ring,
      ← ENNReal.ofReal_add (c_pos j).le (by linarith [r_pos j])]
  rw [← hvol]
  apply measure_mono
  intro x hx
  rcases hx with hx|hx
  · have hx' : 0 ≤ x ∧ x < c j := hx
    refine ⟨⟨hx'.1,(hx'.2.trans hc).le⟩,?_⟩
    change t < |f x|
    rw [abs_of_pos (f_pos x)]
    have h := (superlevel_exact (j:=j) (δ:=0) le_rfl (eps_pos j).le).2 (by simpa using hx'.2 : x < c j-0)
    simp only [mul_zero,add_zero] at h
    linarith
  · have hx' : start j+12*r j ≤ x ∧ x ≤ start j+15*r j := hx
    refine ⟨⟨by linarith [hx'.1,start_nonneg j,r_pos j],(hx'.2.trans_lt hB).le⟩,?_⟩
    change t < |f x|
    rw [abs_of_pos (f_pos x),f_plateau hx'.1 hx'.2]
    exact ht

theorem dist_f_two : dist f 2 = 0 := by
  unfold dist
  have heq : Icc (0:ℝ) 1 ∩ {x | 2 < |f x|} = ∅ := by
    ext x
    simp only [mem_inter_iff,Set.mem_Icc,mem_setOf_eq,mem_empty_iff_false,abs_of_pos (f_pos x)]
    exact ⟨fun h => (not_lt_of_ge (f_bounds x).2 h.2).elim,False.elim⟩
  rw [heq,measure_empty]

def lowerLevels (s : ℝ) : Set ℝ := {y | 0<y ∧ dist f y < ENNReal.ofReal s}
theorem levels_bdd (s : ℝ) : BddBelow (lowerLevels s) := ⟨0,fun _ hy => hy.1.le⟩
theorem levels_nonempty {s : ℝ} (hs : 0<s) : (lowerLevels s).Nonempty :=
  ⟨2,by change 0<(2:ℝ) ∧ dist f 2 < ENNReal.ofReal s; rw [dist_f_two]; simpa using hs⟩
theorem rearr_def {s : ℝ} (hs : 0<s) : rearr f s = sInf (lowerLevels s) := by simp [rearr,hs,lowerLevels]

theorem rearr_bounds (s : ℝ) : 0 ≤ rearr f s ∧ rearr f s ≤ 2 := by
  by_cases hs : 0 < s
  · rw [rearr_def hs]
    constructor
    · exact le_csInf (levels_nonempty hs) (fun _ hy => hy.1.le)
    · apply csInf_le (levels_bdd s)
      change 0<(2:ℝ) ∧ dist f 2 < ENNReal.ofReal s
      rw [dist_f_two]
      simpa using hs
  · simp [rearr,hs]

theorem rearr_antitone : Antitone (rearr f) := by
  intro x y hxy
  by_cases hx : 0<x
  · have hy := hx.trans_le hxy
    rw [rearr_def hx,rearr_def hy]
    exact csInf_le_csInf (levels_bdd y) (levels_nonempty hx) (fun t ht =>
      ⟨ht.1,ht.2.trans_le (ENNReal.ofReal_le_ofReal hxy)⟩)
  · rw [show rearr f x=2 by simp [rearr,hx]]
    exact (rearr_bounds y).2

theorem rearr_measurable : Measurable (rearr f) := rearr_antitone.measurable

theorem rearr_left {j : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < eps j) :
    rearr f (c j-δ) = middle j+slope j*δ := by
  have hs : 0 < c j-δ := by linarith [(local_inside j).1]
  have hA := slope_pos j
  rw [rearr_def hs]
  apply le_antisymm
  · by_contra! h
    let d' := (δ+min (eps j) ((sInf (lowerLevels (c j-δ))-middle j)/slope j))/2
    have hmin : δ < min (eps j) ((sInf (lowerLevels (c j-δ))-middle j)/slope j) :=
      lt_min hδ ((lt_div_iff₀ hA).2 (by linarith))
    have hd' : δ < d' := by unfold d'; linarith
    have hd'e : d' < eps j := by unfold d'; linarith [min_le_left (eps j) ((sInf (lowerLevels (c j-δ))-middle j)/slope j)]
    have hd's : d' < (sInf (lowerLevels (c j-δ))-middle j)/slope j := by
      unfold d'
      linarith [min_le_right (eps j) ((sInf (lowerLevels (c j-δ))-middle j)/slope j),hmin]
    have hpos : 0 ≤ d' := hδ0.trans hd'.le
    have hmem : middle j+slope j*d' ∈ lowerLevels (c j-δ) := by
      refine ⟨by nlinarith [middle_positive j,mul_nonneg hA.le hpos],?_⟩
      rw [dist_f_exact hpos hd'e.le]
      exact (ENNReal.ofReal_lt_ofReal_iff hs).2 (by linarith)
    have hsup := csInf_le (levels_bdd (c j-δ)) hmem
    have hmul := (lt_div_iff₀ hA).1 hd's
    linarith
  · apply le_csInf (levels_nonempty hs)
    intro y hy
    by_contra! hylt
    have hyp := hy.2
    by_cases hym : y ≤ middle j
    · have hdist := (dist_antitone f hym)
      rw [dist_middle] at hdist
      exact (not_lt_of_ge ((ENNReal.ofReal_le_ofReal (show c j-δ ≤ c j by linarith)).trans hdist)) hyp
    · let d' := (y-middle j)/slope j
      have hd'0 : 0 ≤ d' := div_nonneg (by linarith) hA.le
      have hd' : d' < δ := (div_lt_iff₀ hA).2 (by linarith)
      have hd'e : d' ≤ eps j := (hd'.trans hδ).le
      have hy_eq : y = middle j+slope j*d' := by unfold d'; field_simp [hA.ne']; ring
      rw [hy_eq,dist_f_exact hd'0 hd'e] at hyp
      exact not_lt_of_ge (ENNReal.ofReal_le_ofReal (by linarith)) hyp

theorem rearr_middle (j : ℕ) : rearr f (c j)=middle j := by
  simpa using rearr_left (j:=j) (δ:=0) le_rfl (eps_pos j)

theorem rearr_plateau {j : ℕ} {s : ℝ} (hl : c j ≤ s) (hu : s < c j+3*r j) :
    rearr f s = middle j := by
  have hs := (c_pos j).trans_le hl
  apply le_antisymm
  · exact (rearr_antitone hl).trans_eq (rearr_middle j)
  · rw [rearr_def hs]
    apply le_csInf (levels_nonempty hs)
    intro y hy
    by_contra! ht
    have hvol := dist_below_middle ht
    have horder := ENNReal.ofReal_le_ofReal hu.le
    exact not_lt_of_ge (horder.trans hvol) hy.2
end
end Kolyada
