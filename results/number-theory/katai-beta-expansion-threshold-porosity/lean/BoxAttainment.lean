import BoxLimsup
import Nullity
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace Katai
noncomputable section

-- The infimum of natural covering cardinalities is actually attained when a
-- finite cover exists. This confirms coverNumber is the exact minimal count.
theorem coverNumber_attained {E : Set ℝ} {ε : ℝ} (hex : ∃ F : Finset ℝ,Covers E ε F) :
    ∃ F : Finset ℝ,Covers E ε F ∧ F.card=coverNumber E ε := by
  obtain ⟨A,hA⟩ := hex
  have hn : ({n : ℕ | ∃ F : Finset ℝ,Covers E ε F ∧ F.card≤n}).Nonempty := ⟨A.card,A,hA,le_rfl⟩
  have hm := Nat.sInf_mem hn
  change ∃ F : Finset ℝ,Covers E ε F ∧ F.card≤coverNumber E ε at hm
  obtain ⟨F,hF,hc⟩ := hm
  exact ⟨F,hF,le_antisymm hc (coverNumber_le hF)⟩

theorem residual_zero_init {q η : ℝ} (hq : 1<q) (ha : Admissible q η) (t : Bool) (n : ℕ) :
    residual q η t 0 n=0 := by
  have hη : 0<η := (inv_pos.mpr (q_pos hq)).trans_le ha.1
  induction n with
  | zero => rfl
  | succ n ih =>
    change step q η t (residual q η t 0 n)=0
    rw [ih]
    simp [step,digit_of_lt t hη]

theorem zero_mem_agreement {q a b : ℝ} (hq : 1<q) (ha : Admissible q a)
    (hb : Admissible q b) (ta tb : Bool) : (0:ℝ)∈agreement q a b ta tb := by
  have hapos : 0<a := (inv_pos.mpr (q_pos hq)).trans_le ha.1
  have hbpos : 0<b := (inv_pos.mpr (q_pos hq)).trans_le hb.1
  refine ⟨⟨le_rfl,(L_pos hq).le⟩,?_⟩
  intro n
  unfold expansion
  rw [residual_zero_init hq ha ta n,residual_zero_init hq hb tb n,digit_of_lt ta hapos,digit_of_lt tb hbpos]

theorem agreement_cover_attained {q a b : ℝ} (hq : 1<q) (ha : Admissible q a)
    (hb : Admissible q b) (hab : a<b) (ta tb : Bool) {ε : ℝ} (hε : 0<ε) :
    (∃ F : Finset ℝ,Covers (agreement q a b ta tb) ε F ∧
      F.card=coverNumber (agreement q a b ta tb) ε) ∧
    0<coverNumber (agreement q a b ta tb) ε := by
  obtain ⟨m,hm,hsmall⟩ := exists_dyadic_block (porosityConstant_pos hq hab)
  let ε' := min ε (L q)
  have he' : 0<ε' := lt_min hε (L_pos hq)
  have h := grid_cover_exponent (L_pos hq) (fun _ hx=>hx.1)
    (agreement_porous hq ha hb hab ta tb) (dyadic_N_ge_two hm) (dyadic_small hsmall)
  obtain ⟨_,C,hC,r,hr,hcover⟩ := h
  let w := min ε r
  have hw : 0<w := lt_min hε hr
  obtain ⟨F,hF,_⟩ := hcover w hw (min_le_right _ _)
  have hex : ∃ F : Finset ℝ,Covers (agreement q a b ta tb) ε F :=
    ⟨F,enlarge_cover (min_le_left _ _) hF⟩
  obtain ⟨A,hA,hcard⟩ := coverNumber_attained hex
  refine ⟨⟨A,hA,hcard⟩,?_⟩
  rw [←hcard]
  obtain ⟨l,hl,_⟩ := hA 0 (zero_mem_agreement hq ha hb ta tb)
  exact Finset.card_pos.mpr ⟨l,hl⟩

theorem boxRatio_actual_positive {q a b : ℝ} (hq : 1<q) (ha : Admissible q a)
    (hb : Admissible q b) (hab : a<b) (ta tb : Bool) {ε : ℝ} (hε : 0<ε) :
    boxRatio (agreement q a b ta tb) ε =
      Real.log (coverNumber (agreement q a b ta tb) ε : ℝ)/Real.log ε⁻¹ := by
  unfold boxRatio
  have hp := (agreement_cover_attained hq ha hb hab ta tb hε).2
  have hl : (1:ℝ)≤(coverNumber (agreement q a b ta tb) ε:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hp.ne')
  rw [max_eq_right hl]

#print axioms agreement_cover_attained
end
end Katai
