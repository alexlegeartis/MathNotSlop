import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.ENNReal.Inv
noncomputable section
open Real Set Filter Function
namespace Raissouli
abbrev Pos := {t:ℝ // 0<t}

def w (F:ℝ→ℝ) (t:Pos) : ℝ := Real.log (F t)/t
def amplitude (F:ℝ→ℝ) : ℝ := sSup (Set.range fun t:Pos=>|w F t|)
def expAllowed (F:ℝ→ℝ) (p:ℝ) : Prop :=
  ∀ t:ℝ,0≤t→Real.exp (-t)≤(F t)^p ∧ (F t)^p≤Real.exp t

def indexSet (F:ℝ→ℝ) : Set ℝ :=
  {s | 0≤s ∧ ∀ p:ℝ,0≤p→p≤s→expAllowed F p}

def profileIndex (F:ℝ→ℝ) : ENNReal :=
  sSup (ENNReal.ofReal '' indexSet F)

theorem allowed_iff {F:ℝ→ℝ} (h0:F 0=1) (hpos:∀ t,0≤t→0<F t)
    {p:ℝ} (hp:0≤p) :
    expAllowed F p ↔ ∀ t:Pos,p*|w F t|≤1 := by
  constructor
  · intro h t
    obtain ⟨hl,hu⟩ := h t t.2.le
    have H := hpos t t.2.le
    have HR : 0<(F t)^p := Real.rpow_pos_of_pos H _
    have hl' := Real.log_le_log (Real.exp_pos _) hl
    have hu' := Real.log_le_log HR hu
    rw [Real.log_exp,Real.log_rpow H] at hl'
    rw [Real.log_exp,Real.log_rpow H] at hu'
    unfold w
    rw [abs_div,abs_of_pos t.2,← mul_div_assoc,← abs_of_nonneg hp,← abs_mul]
    -- With t positive this is just the pair of logarithmic inequalities.
    apply (div_le_iff₀ t.2).mpr
    apply abs_le.mpr
    constructor <;> nlinarith
  · intro h t ht
    rcases ht.eq_or_lt with he|ht'
    · subst t
      simp [h0]
    · have H := h ⟨t,ht'⟩
      have hf := hpos t ht
      have HR : 0<(F t)^p := Real.rpow_pos_of_pos hf _
      change p*|Real.log (F t)/t|≤1 at H
      rw [abs_div,abs_of_pos ht',← mul_div_assoc,← abs_of_nonneg hp,← abs_mul] at H
      have H' := (div_le_iff₀ ht').mp H
      have H'' := abs_le.mp (show |p*Real.log (F t)|≤t by simpa using H')
      constructor
      · apply (Real.log_le_log_iff (Real.exp_pos _) HR).mp
        rw [Real.log_exp,Real.log_rpow hf]
        linarith [H''.1]
      · apply (Real.log_le_log_iff HR (Real.exp_pos _)).mp
        rw [Real.log_exp,Real.log_rpow hf]
        linarith [H''.2]

theorem amp_bound {F:ℝ→ℝ} (hb:BddAbove (Set.range fun t:Pos=>|w F t|)) (t:Pos) :
    |w F t|≤amplitude F := le_csSup hb (mem_range_self t)

theorem amp_nonneg {F:ℝ→ℝ} (hb:BddAbove (Set.range fun t:Pos=>|w F t|)) : 0≤amplitude F :=
  (abs_nonneg _).trans (amp_bound hb ⟨1,by norm_num⟩)

theorem amp_le {F:ℝ→ℝ} {a:ℝ} (h:∀ t:Pos,|w F t|≤a) : amplitude F≤a :=
  csSup_le ⟨_,mem_range_self ⟨1,by norm_num⟩⟩ (by rintro x ⟨t,rfl⟩; exact h t)

theorem amp_bdd {F:ℝ→ℝ} {a:ℝ} (h:∀ t:Pos,|w F t|≤a) :
    BddAbove (Set.range fun t:Pos=>|w F t|) :=
  ⟨a,by rintro x ⟨t,rfl⟩; exact h t⟩

theorem allowed_amp {F:ℝ→ℝ} (h0:F 0=1) (hpos:∀ t,0≤t→0<F t)
    (hb:BddAbove (Set.range fun t:Pos=>|w F t|)) {p:ℝ} (hp:0≤p) :
    expAllowed F p ↔ p*amplitude F≤1 := by
  rw [allowed_iff h0 hpos hp]
  constructor
  · intro h
    rcases hp.eq_or_lt with rfl|hp'
    · simp
    · have H : amplitude F≤1/p := amp_le fun t=>
        (le_div_iff₀ hp').mpr (by rw [mul_comm]; exact h t)
      nlinarith [(le_div_iff₀ hp').mp H]
  · intro h t
    exact (mul_le_mul_of_nonneg_left (amp_bound hb t) hp).trans h

theorem mem_indexSet {F:ℝ→ℝ} (h0:F 0=1) (hpos:∀ t,0≤t→0<F t)
    (hb:BddAbove (Set.range fun t:Pos=>|w F t|)) (s:ℝ) :
    s∈indexSet F ↔ 0≤s ∧ s*amplitude F≤1 := by
  constructor
  · rintro ⟨hs,h⟩
    exact ⟨hs,(allowed_amp h0 hpos hb hs).mp (h s hs le_rfl)⟩
  · rintro ⟨hs,h⟩
    refine ⟨hs,fun p hp hps=>(allowed_amp h0 hpos hb hp).mpr ?_⟩
    exact (mul_le_mul_of_nonneg_right hps (amp_nonneg hb)).trans h

theorem index_reciprocal {F:ℝ→ℝ} (h0:F 0=1) (hpos:∀ t,0≤t→0<F t)
    (hb:BddAbove (Set.range fun t:Pos=>|w F t|)) :
    profileIndex F=(ENNReal.ofReal (amplitude F))⁻¹ := by
  rcases (amp_nonneg hb).eq_or_lt with hz|ha
  · have he : amplitude F=0 := hz.symm
    rw [he,ENNReal.ofReal_zero,ENNReal.inv_zero]
    unfold profileIndex
    apply eq_top_iff.mpr
    by_contra h
    have hn : sSup (ENNReal.ofReal '' indexSet F) ≠ ⊤ := by exact ne_top_of_lt (lt_of_not_ge h)
    let s := (sSup (ENNReal.ofReal '' indexSet F)).toReal+1
    have hs : 0≤s := by dsimp [s]; positivity
    have hmem : s∈indexSet F := (mem_indexSet h0 hpos hb s).mpr (by simp [he,hs])
    have H : ENNReal.ofReal s≤sSup (ENNReal.ofReal '' indexSet F) :=
      le_sSup ⟨s,hmem,rfl⟩
    have H' := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hn).mpr H
    rw [ENNReal.toReal_ofReal hs] at H'
    dsimp [s] at H'
    linarith
  · rw [← ENNReal.ofReal_inv_of_pos ha]
    unfold profileIndex
    apply le_antisymm
    · apply sSup_le
      rintro x ⟨s,hs,rfl⟩
      have H := (mem_indexSet h0 hpos hb s).mp hs
      apply ENNReal.ofReal_le_ofReal
      rw [← one_div]
      exact (le_div_iff₀ ha).mpr H.2
    · apply le_sSup
      refine ⟨(amplitude F)⁻¹,?_ ,rfl⟩
      apply (mem_indexSet h0 hpos hb _).mpr
      exact ⟨inv_nonneg.mpr ha.le,by rw [inv_mul_cancel₀ ha.ne']⟩

theorem reciprocal_index {F:ℝ→ℝ} (h0:F 0=1) (hpos:∀ t,0≤t→0<F t)
    (hb:BddAbove (Set.range fun t:Pos=>|w F t|)) :
    (profileIndex F)⁻¹=ENNReal.ofReal (amplitude F) := by
  rw [index_reciprocal h0 hpos hb,inv_inv]

end Raissouli
