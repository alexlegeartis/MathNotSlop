import Paintbox
import Mathlib.Data.ENNReal.Inv
namespace EPPF
open scoped ENNReal
open MeasureTheory Filter

theorem cap_last (w : ℕ→ℝ≥0∞) (hw : Antitone w) (k : ℕ) :
    capacity w (k+1) ↔ 0<w k :=
  ⟨fun h=>h k (Nat.lt_succ_self _),fun h i hi=>h.trans_le (hw (by omega))⟩

theorem cap_failure (w : ℕ→ℝ≥0∞) (hw : Antitone w) (k : ℕ) :
    ¬capacity w (k+1) ↔ ∀ i≥k, w i=0 := by
  rw [cap_last w hw]
  constructor
  · intro h i hi
    exact le_antisymm ((hw hi).trans (le_of_not_gt h)) bot_le
  · intro H hd
    exact hd.ne' (H k le_rfl)

theorem one_atom_total (s : Mass) (hp : ProperMass s) (h : ¬capacity s.1 2) :
    s.2+s.1 0=1 := by
  have E : ∑' i, s.1 i=s.1 0 := by
    apply tsum_eq_single
    intro i hi
    exact (cap_failure s.1 hp.1 1).mp h i (by omega)
  simpa [E] using hp.2

theorem one_dust_mass (s : Mass) (hp : ProperMass s) (h : ¬capacity s.1 2) :
    0<s.2 ↔ s.1 0<1 := by
  have E := one_atom_total s hp h
  have h₀ : s.1 0≤1 := by rw [← E];exact le_add_self
  have h₁ : s.1 0≠∞ := ne_of_lt (h₀.trans_lt ENNReal.one_lt_top)
  constructor
  · intro hd
    rw [← E]
    simpa [add_comm] using ENNReal.lt_add_right h₁ hd.ne'
  · intro hm
    by_contra! hno
    have Z : s.2=0 := le_antisymm hno bot_le
    rw [Z,zero_add] at E
    exact hm.ne E

theorem one_dust_parameter (R : PaintLaw) (ho : OneAtom R) :
    (∀ᵐ s ∂R.μ, 0<s.2) ↔ ∀ᵐ s ∂R.μ, s.1 0<1 := by
  constructor
  · intro H
    filter_upwards [H,R.proper,ho] with x hx hp ho
    exact (one_dust_mass x hp ho).mp hx
  · intro H
    filter_upwards [H,R.proper,ho] with x hx hp ho
    exact (one_dust_mass x hp ho).mpr hx

theorem two_family_semantics (R : PaintLaw) :
    TwoOrDust R ↔ ∀ᵐ s ∂R.μ, (s.2=1 ∧ ∀ i, s.1 i=0) ∨ (s.2=0 ∧ ∀ i≥2, s.1 i=0) := by
  constructor
  · intro H
    filter_upwards [H,R.proper] with s h hp
    rcases h.2 with z|c
    · exact Or.inr ⟨z,(cap_failure s.1 hp.1 2).mp h.1⟩
    · left
      have E : ∀ i, s.1 i=0 := fun i=>(cap_failure s.1 hp.1 0).mp c i (Nat.zero_le _)
      refine ⟨?_,E⟩
      simpa [E] using hp.2
  · intro H
    filter_upwards [H,R.proper] with s h hp
    rcases h with ⟨d,w⟩|⟨d,w⟩
    · exact ⟨(cap_failure s.1 hp.1 2).mpr fun i _=>w i,Or.inr ((cap_failure s.1 hp.1 0).mpr fun i _=>w i)⟩
    · exact ⟨(cap_failure s.1 hp.1 2).mpr w,Or.inl d⟩
end EPPF
