import Simultaneous
import BoxAttainment
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace Katai
noncomputable section

-- Literal source conventions on the shared initial interval.
theorem regular_rule (η x : ℝ) : digit η true x=(if x<η then 0 else 1) := by
  by_cases h : x<η
  · simp [digit,h]
  · simp [digit,h]
theorem quasi_regular_rule (η x : ℝ) : digit η false x=(if x≤η then 0 else 1) := by
  rcases lt_trichotomy x η with h|h|h
  · simp [digit,h,h.le]
  · simp [digit,h]
  · simp [digit,h,not_lt_of_ge h.le,not_le_of_gt h]
theorem source_threshold_interval {q η : ℝ} (hq : 1<q) :
    Admissible q η ↔ theta q≤η ∧ η≤(theta q)^2/(1-theta q) := by
  have hp := q_pos hq
  have hnon : q-1≠0 := by linarith
  have he : theta q*L q=(theta q)^2/(1-theta q) := by
    unfold theta L
    have hh : 1-q⁻¹=(q-1)/q := by field_simp [hp.ne']
    rw [hh]
    field_simp [hp.ne',hnon]
  unfold Admissible
  rw [he]

-- Positive, finite measure actual beta-expansions; no hidden external theorem.
theorem original_conjecture6 (q a b : ℝ) (hq : 1<q) (_hq2 : q<2)
    (ha : Admissible q a) (hb : Admissible q b) (hab : a<b) :
    volume (agreement q a b true true)=0 := agreement_volume_zero hq ha hb hab true true

theorem arbitrary_tie_nullity (q a b : ℝ) (hq : 1<q) (_hq2 : q<2)
    (ha : Admissible q a) (hb : Admissible q b) (hab : a<b) (ta tb : Bool) :
    volume (agreement q a b ta tb)=0 := agreement_volume_zero hq ha hb hab ta tb

-- The closed-interval porosity formulation implies the same hole in every
-- interval with these endpoints, regardless of inclusion of either endpoint.
theorem interval_hole (q a b : ℝ) (hq : 1<q) (ha : Admissible q a)
    (hb : Admissible q b) (hab : a<b) (ta tb : Bool)
    {l r : ℝ} (hl : 0≤l) (hlr : l<r) (hr : r≤L q)
    {J : Set ℝ} (hJ : Ioo l r⊆J) :
    ∃ u v : ℝ,Ioo u v⊆J ∧ porosityConstant q a b*(r-l)≤v-u ∧ u<v ∧
      Disjoint (Ioo u v) (agreement q a b ta tb) := by
  obtain ⟨u,v,hu,hv,hlen,hd⟩ := agreement_porous hq ha hb hab ta tb l r hl hlr hr
  have hp := mul_pos (porosityConstant_pos hq hab) (sub_pos.mpr hlr)
  exact ⟨u,v,(show Ioo u v⊆Ioo l r from fun _ hx=>⟨hu.trans_lt hx.1,hx.2.trans_le hv⟩).trans hJ,
    hlen,sub_pos.mp (hp.trans_le hlen),hd⟩

theorem exact_dyadic_cover (q a b : ℝ) (hq : 1<q) (ha : Admissible q a)
    (hb : Admissible q b) (hab : a<b) (ta tb : Bool)
    (m : ℕ) (hm : 1≤m) (hsmall : (2:ℝ)⁻¹^m<porosityConstant q a b/3)
    (j : ℕ) :
    ∃ F : Finset ℝ,F.card≤(2^m-1)^j ∧
      Covers (agreement q a b ta tb) (L q/(2:ℝ)^(m*j)) F := by
  obtain ⟨F,hF,hcov,_⟩ := level_covers (L_pos hq) (fun _ hx=>hx.1)
    (agreement_porous hq ha hb hab ta tb) (dyadic_N_ge_two hm) (dyadic_small hsmall) j
  refine ⟨F,hF,?_⟩
  simpa only [gridWidth,Nat.cast_pow,Nat.cast_ofNat,pow_mul] using hcov

theorem exact_box_bound (q a b : ℝ) (hq : 1<q) (ha : Admissible q a)
    (hb : Admissible q b) (hab : a<b) (ta tb : Bool)
    (m : ℕ) (hm : 1≤m) (hsmall : (2:ℝ)⁻¹^m<porosityConstant q a b/3) :
    upperBoxDimLimsup (agreement q a b ta tb)≤Real.log ((2:ℝ)^m-1)/((m:ℝ)*Real.log 2) ∧
    upperBoxDim (agreement q a b ta tb)≤Real.log ((2:ℝ)^m-1)/((m:ℝ)*Real.log 2) ∧
    Real.log ((2:ℝ)^m-1)/((m:ℝ)*Real.log 2)<1 := by
  have hl := upper_box_limsup_from_grid (L_pos hq) (fun _ hx=>hx.1)
    (agreement_porous hq ha hb hab ta tb) (dyadic_N_ge_two hm) (dyadic_small hsmall)
  have he := upper_box_from_grid (L_pos hq) (fun _ hx=>hx.1)
    (agreement_porous hq ha hb hab ta tb) (dyadic_N_ge_two hm) (dyadic_small hsmall)
  rw [dyadic_exponent_eq m hm] at hl he
  exact ⟨hl,he.1,he.2⟩

theorem exact_box_strict (q a b : ℝ) (hq : 1<q) (ha : Admissible q a)
    (hb : Admissible q b) (hab : a<b) (ta tb : Bool) :
    upperBoxDimLimsup (agreement q a b ta tb)<1 := by
  obtain ⟨m,hm,hs⟩ := exists_dyadic_block (porosityConstant_pos hq hab)
  have h := exact_box_bound q a b hq ha hb hab ta tb m hm hs
  exact h.1.trans_lt h.2.2

-- Full note: pairwise nullity, uniform relative hole, explicit conventional
-- box-dimension estimate at every eligible m, and simultaneous separation.
theorem full_note (q : ℝ) (hq : 1<q) (_hq2 : q<2) :
    (∀ a b : ℝ,Admissible q a → Admissible q b → a<b → ∀ ta tb : Bool,
      volume (agreement q a b ta tb)=0 ∧
      UniformPorous (agreement q a b ta tb) (L q) (porosityConstant q a b) ∧
      (∀ m : ℕ,1≤m → (2:ℝ)⁻¹^m<porosityConstant q a b/3 →
        upperBoxDimLimsup (agreement q a b ta tb)≤Real.log ((2:ℝ)^m-1)/((m:ℝ)*Real.log 2) ∧
        Real.log ((2:ℝ)^m-1)/((m:ℝ)*Real.log 2)<1)) ∧
    (∀ᵐ x ∂(volume : Measure ℝ),x∈Icc 0 (L q) →
      ∀ a b : ℝ,∀ ta tb : Bool,Admissible q a → Admissible q b → a≠b →
        ∃ n : ℕ,expansion q a ta x n≠expansion q b tb x n) := by
  refine ⟨?_,simultaneous_distinct hq⟩
  intro a b ha hb hab ta tb
  refine ⟨agreement_volume_zero hq ha hb hab ta tb,agreement_porous hq ha hb hab ta tb,?_⟩
  intro m hm hs
  have h := exact_box_bound q a b hq ha hb hab ta tb m hm hs
  exact ⟨h.1,h.2.2⟩

#check regular_rule
#check quasi_regular_rule
#check source_threshold_interval
#check agreement
#check expansion_represents
#check original_conjecture6
#check arbitrary_tie_nullity
#check agreement_porous
#check interval_hole
#check exact_dyadic_cover
#check exact_box_bound
#check exact_box_strict
#check simultaneous_distinct
#check full_note
#print axioms expansion_represents
#print axioms original_conjecture6
#print axioms arbitrary_tie_nullity
#print axioms agreement_porous
#print axioms interval_hole
#print axioms exact_dyadic_cover
#print axioms exact_box_bound
#print axioms exact_box_strict
#print axioms simultaneous_distinct
#print axioms full_note
end
end Katai
