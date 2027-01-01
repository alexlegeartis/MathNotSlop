import PatternDensity

namespace Erd980

open Finset Filter
open Classical
open scoped Topology BigOperators

variable {j d : ℕ}

lemma zero_vector_iff (M a d : ℕ) (q : Fin j → ℕ) : AcceptVector M a d q 0 ↔
    Odd d ∨ ∀ b : Binary j, AllowedBinary M q b → quadChar (discr (squarefreeProduct q b)) a=1 := by
  simp [AcceptVector, eq_comm]

noncomputable def tailDensity (M a d : ℕ) (q : Fin j → ℕ) : ℝ :=
  if Odd d ∨ ∀ b : Binary j, AllowedBinary M q b → quadChar (discr (squarefreeProduct q b)) a=1 then
    (relationCount M d q:ℝ) / ((Nat.totient M:ℝ)*(d:ℝ)^j) else 0

lemma all_zero_count (M a d : ℕ) (q : Fin j → ℕ) :
    Nat.card {t : Fin j → ZMod d // AcceptVector M a d q t ∧ ∀ i, t i=0 ↔ (true:Bool)=true} =
      if AcceptVector M a d q 0 then 1 else 0 := by
  classical
  by_cases h : AcceptVector M a d q 0
  · rw [if_pos h]
    letI : Unique {t : Fin j → ZMod d // AcceptVector M a d q t ∧ ∀ i, t i=0 ↔ (true:Bool)=true} :=
      { default := ⟨0,h,by simp⟩
        uniq := fun u => Subtype.ext (funext fun i => (u.property.2 i).mpr rfl) }
    exact Nat.card_unique
  · rw [if_neg h]
    letI : IsEmpty {t : Fin j → ZMod d // AcceptVector M a d q t ∧ ∀ i, t i=0 ↔ (true:Bool)=true} :=
      ⟨fun u => h ((show u.val=0 from funext (fun i => (u.property.2 i).mpr rfl)) ▸ u.property.1)⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- The all-zero-pattern special case (3), with no asymptotic uniformity assumption. -/
theorem exact_tail_density (P : AlgebraPriors) {M a d : ℕ} (hM : 2≤M) (ha : Reduced M a)
    (hd : 1<d) (hdM : d∣M) (hda : d∣a-1) {q : Fin j → ℕ} (hq : ∀ i,(q i).Prime)
    (hinj : Function.Injective q) :
    Tendsto (fun X => scale X * ((powerPattern M a d X q (fun _=>true)).card:ℝ)) atTop
      (𝓝 (tailDensity M a d q)) := by
  classical
  obtain ⟨h,hc⟩ := exact_pattern_density P hM ha hd hdM hda hq hinj (fun _=>true)
  unfold patternDensity at h
  rw [all_zero_count] at h
  by_cases hz : AcceptVector M a d q 0
  · rw [if_pos hz, Nat.cast_one] at h
    unfold tailDensity
    rw [if_pos ((zero_vector_iff M a d q).mp hz)]
    have hcard : (Nat.card {t : Fin j → ZMod d // AcceptVector M a d q t}:ℝ) * (relationCount M d q:ℝ) = (d:ℝ)^j := by exact_mod_cast hc
    have hφ : (Nat.totient M:ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0<M)).ne'
    have hA : (Nat.card {t : Fin j → ZMod d // AcceptVector M a d q t}:ℝ)≠0 := by
      intro he
      rw [he,zero_mul] at hcard
      exact (pow_ne_zero _ (by exact_mod_cast (show d≠0 by omega))) hcard.symm
    have hD : ((d:ℝ)^j)≠0 := pow_ne_zero _ (by exact_mod_cast (show d≠0 by omega))
    convert h using 2
    rw [← hcard]
    have hR : (relationCount M d q:ℝ) ≠ 0 := by intro he; rw [he,mul_zero] at hcard; exact hD hcard.symm
    field_simp [hR]
  · rw [if_neg hz, Nat.cast_zero, zero_div] at h
    unfold tailDensity
    rw [if_neg ((zero_vector_iff M a d q).not.mp hz)]
    exact h

end Erd980
