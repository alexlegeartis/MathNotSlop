import Cover
import Mass
namespace LowerAssouad
open Set MeasureTheory
noncomputable section

/-- Source dimensions, with minimal covering number expressed by finite covers. -/
def lowerDim : ℝ := sSup {t : ℝ | lowerExp t}
def upperDim : ℝ := sInf {t : ℝ | upperExp t}
def regDim (μ : Measure F) : ℝ := sSup {t : ℝ | regExp μ t}

theorem lower_le_upper {t u : ℝ} (ht : lowerExp t) (hu : upperExp u) : t≤u := by
  obtain ⟨ht0,c,hc,HC⟩ := ht
  obtain ⟨hu0,C,hC,HU⟩ := hu
  obtain ⟨x,hx⟩ := F_nonempty
  let xx : F := ⟨x,hx⟩
  by_contra htu
  have htu' : u<t := lt_of_not_ge htu
  let a := (5:ℝ)^(t-u)
  have ha : 1<a := by
    dsimp [a]
    exact Real.one_lt_rpow (by norm_num) (by linarith)
  have H (k : ℕ) : a^(k+1)≤C/c := by
    let R : ℝ := 1/5
    let r := R*scale (k+1)
    have hr : 0<r := by dsimp [r,R]; positivity [scale_pos (k+1)]
    have hrr : r<R := by
      dsimp [r,R]
      have h := scale_lt (show 0<k+1 by omega)
      rw [scale_zero] at h
      linarith
    have hR : R<Metric.diam F := by
      dsimp [R]
      have h := F_diam_lower
      linarith
    obtain ⟨S,hS,hS'⟩ := HU xx r R hr hrr hR
    have HH := (HC xx r R hr hrr hR S hS).trans hS'
    have he : R/r=(5:ℝ)^(k+1) := by
      apply (div_eq_iff (ne_of_gt hr)).mpr
      dsimp [r]
      nlinarith [scale_inverse (k+1)]
    rw [he, pow_rpow_swap, pow_rpow_swap] at HH
    have hp : 0<((5:ℝ)^u)^(k+1) := by positivity
    apply (le_div_iff₀ hc).mpr
    have haeq : a=((5:ℝ)^t)/((5:ℝ)^u) := by
      dsimp [a]
      exact Real.rpow_sub (by norm_num : 0<(5:ℝ)) _ _
    rw [haeq,div_pow]
    calc
      _ = c*((5:ℝ)^t)^(k+1)/((5:ℝ)^u)^(k+1) := by ring
      _ ≤ C := (div_le_iff₀ hp).mpr HH
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (C/c) ha
  have hk' : a^k≤a^(k+1) := by
    rw [pow_succ]
    nlinarith [pow_nonneg (le_of_lt (zero_lt_one.trans ha)) k]
  exact (not_lt_of_ge ((hk'.trans (H k)))) hk

theorem lower_bdd : BddAbove {t : ℝ | lowerExp t} :=
  ⟨sDim, fun _ ht => lower_le_upper ht upper_s⟩

theorem lower_nonempty : {t : ℝ | lowerExp t}.Nonempty :=
  ⟨0,all_lower 0 le_rfl sDim_pos⟩

theorem lowerDim_eq : lowerDim=sDim := by
  apply le_antisymm
  · exact csSup_le lower_nonempty (fun _ ht => lower_le_upper ht upper_s)
  · by_contra h
    have hlt : lowerDim<sDim := lt_of_not_ge h
    have h0 : 0≤lowerDim := le_csSup lower_bdd (all_lower 0 le_rfl sDim_pos)
    let t := (lowerDim+sDim)/2
    have ht0 : 0≤t := by dsimp [t]; linarith [sDim_pos]
    have hts : t<sDim := by dsimp [t]; linarith
    have H := le_csSup lower_bdd (all_lower t ht0 hts)
    change t≤lowerDim at H
    dsimp [t] at H
    linarith

theorem upperDim_eq : upperDim=sDim := by
  have hn : {t : ℝ | upperExp t}.Nonempty := ⟨sDim,upper_s⟩
  have hb : BddBelow {t : ℝ | upperExp t} := ⟨0,fun _ ht => ht.1⟩
  apply le_antisymm
  · exact csInf_le hb upper_s
  · apply le_csInf hn
    intro u hu
    by_contra h
    have hlt : u<sDim := lt_of_not_ge h
    let t := (u+sDim)/2
    have ht0 : 0≤t := by dsimp [t]; linarith [hu.1,sDim_pos]
    have hts : t<sDim := by dsimp [t]; linarith
    have H := lower_le_upper (all_lower t ht0 hts) hu
    dsimp [t] at H
    linarith

theorem regDim_lt (μ : Measure F) [IsFiniteMeasure μ] (hs : FullSupport μ) :
    regDim μ<sDim := by
  obtain ⟨cap,hcap,H⟩ := strict_reg_bound μ hs
  have hn : {t : ℝ | regExp μ t}.Nonempty := ⟨0,reg_zero μ⟩
  exact (csSup_le hn (fun t ht => H t ht)).trans_lt hcap

theorem F_complete : IsComplete F := F_compact.isComplete

#print axioms lowerDim_eq
#print axioms upperDim_eq
#print axioms regDim_lt
end
end LowerAssouad
