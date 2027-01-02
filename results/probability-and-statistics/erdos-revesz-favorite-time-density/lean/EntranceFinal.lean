import RowBound
import BinTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PathCover
import MaxTail
import Edges
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Int.Interval


/-! Consolidated from EntranceScalar.lean; unreplayed downstream module. -/
open MeasureTheory Set Finset Filter Real
namespace ER
open scoped Classical

def HoeffdingInput : Prop :=
  ∀ n : ℕ, 0 < n → ∀ u : ℝ, 0 < u →
  (∑ k ∈ (range (n+1)).filter (fun k : ℕ => u ≤ |2*(k:ℝ)-(n:ℝ)|), bw n k)
    ≤ 2*exp (-(u^2)/(2*n))

variable (D : RowInput) (ν : Measure Stack) [IsProbabilityMeasure ν] (hf : StackFair ν)

include hf in
lemma se_sum {h k : ℕ} (hk : k < h) (p q r : Bool) (X : Finset ℕ)
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ l ≤ h, AP D l h r ≤ c) :
    (∑ x ∈ X, ν.real (SE x h k p q r)) ≤
      bw (h-1) k * AP D (h-1-k) h p * (∑ x ∈ X, BP D k x h q) * c := by
  calc
    _ ≤ ∑ x ∈ X, bw (h-1) k * AP D (h-1-k) h p * BP D k x h q * c :=
      Finset.sum_le_sum fun x _ => se_bound D ν hf hk p q r hc hb
    _ = _ := by rw [Finset.mul_sum,Finset.sum_mul]

noncomputable def three (ν : Measure Stack) (h k : ℕ) (X : Finset ℕ) : ℝ :=
  (∑ x ∈ X, ν.real (SE x h k true false false)) +
  (∑ x ∈ X, ν.real (SE x h k false true false)) +
  (∑ x ∈ X, ν.real (SE x h k false false true))

lemma SP_sum (h : ℕ) (X : Finset ℕ) :
    (∑ x ∈ X, ν.real (SP x h)) ≤ ∑ k ∈ range h, three ν h k X := by
  calc
    _ ≤ ∑ x ∈ X, ∑ k ∈ range h,
        ((ν.real (SE x h k true false false) + ν.real (SE x h k false true false)) +
           ν.real (SE x h k false false true)) := by
      apply Finset.sum_le_sum; intro x hx
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      apply Finset.sum_le_sum; intro k hk
      exact (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    _ = _ := by rw [Finset.sum_comm]; simp only [three,Finset.sum_add_distrib]

variable {e C : ℝ} {h : ℕ}
variable (hC : 0 < C) (hh : 0 < h)
variable (P : ∀ k ≤ h, ∀ p : Bool,
    (∀ X : Finset ℕ, (∑ x ∈ X, BP D k x h p) ≤ C*h) ∧
    ((central e h k ∨ p = true) →
      AP D k h p ≤ (a C e h)^(pp p) ∧
      ∀ X : Finset ℕ, (∑ x ∈ X, BP D k x h p) ≤ h*(a C e h)^(pp p)))

include hf hC hh P in
lemma three_crude {k : ℕ} (hk : k < h) (X : Finset ℕ) :
    three ν h k X ≤ bw (h-1) k * (3*C*h) := by
  have E (p q r : Bool) : (∑ x ∈ X, ν.real (SE x h k p q r)) ≤ bw (h-1) k * (C*h) := by
    refine (se_sum D ν hf hk p q r X zero_le_one fun l _ => AP_le_one D l h r).trans ?_
    rw [mul_one]
    have H₁ : bw (h-1) k * AP D (h-1-k) h p ≤ bw (h-1) k := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (AP_le_one D _ _ _) (bw_nonneg ..)
    exact mul_le_mul H₁ ((P k hk.le q).1 X)
      (Finset.sum_nonneg fun x _ => BP_nonneg ..) (bw_nonneg ..)
  unfold three
  linarith only [E true false false,E false true false,E false false true]

include hf hC hh P in
lemma three_central {k : ℕ} (hk : k < h) (X : Finset ℕ)
    (hc : central e h k ∧ central e h (h-1-k)) :
    three ν h k X ≤ bw (h-1) k * (3*h*(a C e h)^3*max 1 (a C e h)) := by
  have hhR : 0 < (h:ℝ) := by exact_mod_cast hh
  have ha : 0 ≤ a C e h := mul_nonneg hC.le (Real.rpow_nonneg hhR.le _)
  have BP0 : (∑ x ∈ X, BP D k x h false) ≤ h*a C e h := by
    simpa [pp] using ((P k hk.le false).2 (Or.inl hc.1)).2 X
  have BP1 : (∑ x ∈ X, BP D k x h true) ≤ h*(a C e h)^2 := by
    simpa [pp] using ((P k hk.le true).2 (Or.inl hc.1)).2 X
  have AP0 : AP D (h-1-k) h false ≤ a C e h := by
    simpa [pp] using ((P (h-1-k) (by omega) false).2 (Or.inl hc.2)).1
  have AP1 : AP D (h-1-k) h true ≤ (a C e h)^2 := by
    simpa [pp] using ((P (h-1-k) (by omega) true).2 (Or.inl hc.2)).1
  have APl : ∀ l ≤ h, AP D l h true ≤ (a C e h)^2 := by
    intro l hl; simpa [pp] using ((P l hl true).2 (Or.inr rfl)).1
  have E1 := se_sum D ν hf hk true false false X zero_le_one (fun l _ => AP_le_one D l h false)
  have E2 := se_sum D ν hf hk false true false X zero_le_one (fun l _ => AP_le_one D l h false)
  have E3 := se_sum D ν hf hk false false true X (sq_nonneg _) APl
  let w := bw (h-1) k
  let z := a C e h
  have hw : 0 ≤ w := bw_nonneg ..
  have H1 : (∑ x ∈ X, ν.real (SE x h k true false false)) ≤ w*h*z^3 := by
    apply E1.trans
    rw [mul_one]
    calc
      _ ≤ w*z^2*(h*z) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left AP1 hw) BP0
          (Finset.sum_nonneg fun x _ => BP_nonneg ..) (mul_nonneg hw (sq_nonneg _))
      _ = _ := by ring
  have H2 : (∑ x ∈ X, ν.real (SE x h k false true false)) ≤ w*h*z^3 := by
    apply E2.trans; rw [mul_one]
    calc
      _ ≤ w*z*(h*z^2) := mul_le_mul (mul_le_mul_of_nonneg_left AP0 hw) BP1
        (Finset.sum_nonneg fun x _ => BP_nonneg ..) (mul_nonneg hw ha)
      _ = _ := by ring
  have H3 : (∑ x ∈ X, ν.real (SE x h k false false true)) ≤ w*h*z^4 := by
    apply E3.trans
    calc
      _ ≤ w*z*(h*z)*z^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left AP0 hw) BP0
          (Finset.sum_nonneg fun x _ => BP_nonneg ..) (mul_nonneg hw ha)) (sq_nonneg _)
      _ = _ := by ring
  have HM1 : w*h*z^3 ≤ w*h*z^3*max 1 z := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (le_max_left 1 z)
      (mul_nonneg (mul_nonneg hw hhR.le) (pow_nonneg ha _))
  have HM2 : w*h*z^4 ≤ w*h*z^3*max 1 z := by
    calc
      _ = (w*h*z^3)*z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right 1 z)
        (mul_nonneg (mul_nonneg hw hhR.le) (pow_nonneg ha _))
  unfold three
  change _ ≤ w*(3*h*z^3*max 1 z)
  linarith only [H1.trans HM1,H2.trans HM1,H3.trans HM2]

include hf hC hh P in
lemma SP_crude (X : Finset ℕ) : (∑ x ∈ X, ν.real (SP x h)) ≤ 3*C*h := by
  refine (SP_sum ν h X).trans ?_
  calc
    _ ≤ ∑ k ∈ range h, bw (h-1) k*(3*C*h) :=
      Finset.sum_le_sum fun k hk => three_crude D ν hf hC hh P (mem_range.mp hk) X
    _ = _ := by rw [← Finset.sum_mul,bw_sum hh,one_mul]

include hf hC hh P in
lemma SP_precise (X : Finset ℕ) :
    (∑ x ∈ X, ν.real (SP x h)) ≤ 3*h*(a C e h)^3*max 1 (a C e h) +
      (∑ k ∈ (range h).filter (fun k => ¬(central e h k ∧ central e h (h-1-k))), bw (h-1) k) * (3*C*h) := by
  classical
  let G := 3*(h:ℝ)*(a C e h)^3*max 1 (a C e h)
  let J := fun k => central e h k ∧ central e h (h-1-k)
  have hG : 0 ≤ G := by
    have H : 0 ≤ a C e h := mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    unfold G; positivity
  have H : ∀ k ∈ range h, three ν h k X ≤ bw (h-1) k*G +
      if ¬J k then bw (h-1) k*(3*C*h) else 0 := by
    intro k hk
    by_cases hc : J k
    · simpa [hc,G] using three_central D ν hf hC hh P (mem_range.mp hk) X hc
    · simp [hc]
      exact (three_crude D ν hf hC hh P (mem_range.mp hk) X).trans
        (le_add_of_nonneg_left (mul_nonneg (bw_nonneg ..) hG))
  refine (SP_sum ν h X).trans ((Finset.sum_le_sum H).trans ?_)
  rw [Finset.sum_add_distrib,← Finset.sum_mul,bw_sum hh,one_mul,← Finset.sum_filter,← Finset.sum_mul]
end ER

/-! Consolidated from EntranceHeight.lean; unreplayed downstream module. -/
open MeasureTheory Set Finset Filter Real
namespace ER

lemma central_scale {C e : ℝ} (hC : 0 < C) (he : e < 1/8) {h : ℕ} (hh : 0 < h) :
    3*(h:ℝ)*(a C e h)^3*max 1 (a C e h) ≤
      (3*C^3*max 1 C)*(h:ℝ)^(-1/2+3*e) := by
  have hn : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hp : 0 < (h:ℝ) := by linarith
  have ha : a C e h ≤ C := by
    unfold a
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith : -1/2+e ≤ 0)) hC.le
  have E : 3*(h:ℝ)*(a C e h)^3 = (3*C^3)*(h:ℝ)^(-1/2+3*e) := by
    unfold a
    rw [mul_pow,← Real.rpow_mul_natCast hp.le]
    push_cast
    have H : (h:ℝ) * (h:ℝ)^((-1/2+e)*3) = (h:ℝ)^(-1/2+3*e) := by
      conv_lhs => lhs; rw [← Real.rpow_one (h:ℝ)]
      rw [← Real.rpow_add hp]
      congr 1; ring
    calc
      _ = (3*C^3)*((h:ℝ)*(h:ℝ)^((-1/2+e)*3)) := by ring
      _ = _ := by rw [H]
  rw [E]
  calc
    _ ≤ (3*C^3)*(h:ℝ)^(-1/2+3*e)*max 1 C :=
      mul_le_mul_of_nonneg_left (max_le_max_left 1 ha) (by positivity)
    _ = _ := by ring

theorem entrance_height (D : RowInput) (T : TothInput D) (BH : HoeffdingInput)
    (ν : Measure Stack) [IsProbabilityMeasure ν] (hf : StackFair ν)
    {e : ℝ} (he : 0 < e) (he' : e < 1/8) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 0 < h → ∀ X : Finset ℕ,
      (∑ x ∈ X, ν.real (SP x h)) ≤ C*(h:ℝ)^(-1/2+3*e) := by
  obtain ⟨C,hC,P⟩ := T e he
  have H := tendsto_natCast_atTop_atTop.eventually (absorb_bin he (show 0 < (1/8:ℝ) by norm_num))
  obtain ⟨L,hL⟩ := eventually_atTop.mp H
  let M := max L 4
  let C1 := 3*C^3*max 1 C + 6*C
  let C2 := 3*C*(M:ℝ)^2
  have hc1 : 0 < C1 := by unfold C1; positivity
  have hc2 : 0 ≤ C2 := by unfold C2; positivity
  refine ⟨C1+C2,by linarith,?_⟩
  intro h hh X
  have hp : 0 < (h:ℝ) := by exact_mod_cast hh
  have hn : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hpow : 0 ≤ (h:ℝ)^(-1/2+3*e) := Real.rpow_nonneg hp.le _
  by_cases hb : M ≤ h
  · have hh4 : 4 ≤ h := (le_max_right L 4).trans hb
    have E := hL h ((le_max_left L 4).trans hb)
    change (h:ℝ)*exp (-(1/8)*(h:ℝ)^(2*e)) ≤ (h:ℝ)^(-1/2+3*e) at E
    refine (SP_precise D ν hf hC hh (P h hh) X).trans ?_
    have B := bad_bin BH he hh4
    have G := central_scale hC he' hh
    have J := mul_le_mul_of_nonneg_right B (by positivity : 0 ≤ 3*C*(h:ℝ))
    have K := mul_le_mul_of_nonneg_left E (by positivity : 0 ≤ 6*C)
    change _ ≤ (C1+C2)*(h:ℝ)^(-1/2+3*e)
    unfold C1
    nlinarith only [G,J,K,mul_nonneg hc2 hpow]
  · have hm : (h:ℝ) ≤ M := by exact_mod_cast (show h ≤ M by omega)
    have hM : 0 < (M:ℝ) := lt_of_lt_of_le hp hm
    have P1 : (h:ℝ)⁻¹ ≤ (h:ℝ)^(-1/2+3*e) := by
      rw [←Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    have P2 : (1:ℝ) ≤ h*(h:ℝ)^(-1/2+3*e) := by
      calc
        _ = (h:ℝ)*(h:ℝ)⁻¹ := (mul_inv_cancel₀ hp.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left P1 hp.le
    have P3 : (h:ℝ) ≤ (M:ℝ)^2*(h:ℝ)^(-1/2+3*e) := by
      calc
        _ ≤ (h:ℝ)*(h:ℝ)*(h:ℝ)^(-1/2+3*e) := by nlinarith [mul_le_mul_of_nonneg_left P2 hp.le]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hpow
          rw [pow_two]
          exact mul_le_mul hm hm hp.le hM.le
    refine (SP_crude D ν hf hC hh (P h hh) X).trans ?_
    have F := mul_le_mul_of_nonneg_left P3 (by positivity : 0 ≤ 3*C)
    unfold C2
    nlinarith only [F,mul_nonneg hc1.le hpow]
end ER

/-! Consolidated from EntranceCount.lean; unreplayed downstream module. -/
open MeasureTheory Set Filter
namespace ER
def hitEvent (x : ℤ) (h : ℕ) : Set Path :=
  {f | ∃ t, 0 < t ∧ f t = x ∧ two f (t+1) x h}
lemma hit_meas (x : ℤ) (h : ℕ) : MeasurableSet (hitEvent x h) := by
  unfold hitEvent
  rw [setOf_exists]
  apply MeasurableSet.iUnion
  intro t
  by_cases ht : 0 < t
  · simp only [ht,true_and]
    exact (measurableSet_eq_fun (measurable_pi_apply t) measurable_const).inter (two_meas _ _ _)
  · simp [ht]
theorem entrance_count (μ : Measure Path) [IsProbabilityMeasure μ]
    (hw : ∀ᵐ f ∂μ, f 0 = 0 ∧ ∀ i, f (i+1) = f i+1 ∨ f (i+1) = f i-1)
    (N H : ℕ) :
    (∑ t ∈ Finset.Icc 1 N, μ.real {f | startAt f t H}) ≤
      ∑ h ∈ Finset.Icc 1 H, ∑ x ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), μ.real (hitEvent x h) := by
  let T := Finset.Icc 1 N
  let J := Finset.Icc 1 H
  let X := Finset.Icc (-(N:ℤ)) (N:ℤ)
  let A := fun (t h : ℕ) (x : ℤ) => {f : Path | f t = x ∧ two f (t+1) x h}
  have one : ∀ t ∈ T, μ.real {f | startAt f t H} ≤
      ∑ h ∈ J, ∑ x ∈ X, μ.real (A t h x) := by
    intro t ht
    have sub : {f | startAt f t H} ≤ᵐ[μ] ⋃ h ∈ J, ⋃ x ∈ X, A t h x := by
      filter_upwards [hw] with f hf
      rintro ⟨h,hj,e⟩
      have r := reachable hf.1 hf.2 t
      have l := (Finset.mem_Icc.mp ht).2
      exact mem_iUnion₂.mpr ⟨h,hj,mem_iUnion₂.mpr ⟨f t,Finset.mem_Icc.mpr (by omega),rfl,e⟩⟩
    exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae sub)).trans
      ((measureReal_biUnion_finset_le J (fun h => ⋃ x ∈ X, A t h x)).trans
        (Finset.sum_le_sum fun h _ => measureReal_biUnion_finset_le X (A t h)))
  apply (Finset.sum_le_sum one).trans
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro h _
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  have di : Set.PairwiseDisjoint (↑T) (fun t => A t h x) := by
    intro t _ u _ hne
    apply Set.disjoint_left.mpr
    intro f hf hg
    exact hne (visit_unique f hf.1 hg.1 hf.2.1 hg.2.1)
  have me : ∀ t ∈ T, MeasurableSet (A t h x) := fun t _ =>
    (measurableSet_eq_fun (measurable_pi_apply t) measurable_const).inter (two_meas _ _ _)
  rw [← measureReal_biUnion_finset di me]
  apply measureReal_mono _ (measure_ne_top μ _)
  intro f hf
  obtain ⟨t,ht,e⟩ := mem_iUnion₂.mp hf
  exact ⟨t,(Finset.mem_Icc.mp ht).1,e⟩
end ER

/-! Consolidated from Sums.lean; unreplayed downstream module. -/
open Real Finset
namespace ER
theorem sum_half (r : ℕ) :
    ∑ j ∈ range r, ((j:ℝ)+1)^(-(1/2:ℝ)) ≤ 2*√(r:ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,Nat.cast_succ,Real.rpow_neg (by positivity),← sqrt_eq_rpow]
    have h : (√((r:ℝ)+1))⁻¹ ≤ 2*(√((r:ℝ)+1)-√(r:ℝ)) := by
      rw [← one_div,div_le_iff₀ (by positivity)]
      nlinarith [sq_sqrt (show 0 ≤ (r:ℝ)+1 by positivity),sq_sqrt (Nat.cast_nonneg r : (0:ℝ) ≤ r),
        sq_nonneg (√((r:ℝ)+1)-√(r:ℝ))]
    linarith
theorem sum_powers {e : ℝ} (he : 0 < e) (H : ℕ) :
    ∑ h ∈ Finset.Icc 1 H, (h:ℝ)^(-1/2+3*e) ≤ 2*(H:ℝ)^(1/2+3*e) := by
  classical
  by_cases hz : H = 0
  · subst H; simp; positivity
  have hH : 0 < (H:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have eq : Finset.Icc 1 H = (range H).image Nat.succ := by
    ext i
    cases i <;> simp [Nat.succ_le_iff]
  rw [eq,sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
  calc
    _ ≤ ∑ j ∈ range H, ((j:ℝ)+1)^(-(1/2:ℝ))*(H:ℝ)^(3*e) := by
      apply sum_le_sum
      intro j hj
      rw [Nat.cast_succ,Real.rpow_add (by positivity),neg_div]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show j+1 ≤ H from mem_range.mp hj))
          (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul,Real.rpow_add hH,← sqrt_eq_rpow,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (sum_half H) (by positivity)
end ER

/-! Consolidated from SymSum.lean; unreplayed downstream module. -/
open Finset
namespace ER
lemma sym_sum (g : ℤ → ℝ) (hp : ∀ x, 0 ≤ g x) (he : ∀ x, g (-x) = g x) (N : ℕ) :
    ∑ x ∈ Finset.Icc (-(N:ℤ)) N, g x ≤ 2 * ∑ i ∈ range (N+1), g (i:ℤ) := by
  let A := (range (N+1)).image (fun i : ℕ => (i:ℤ))
  let B := (range (N+1)).image (fun i : ℕ => -(i:ℤ))
  have sub : Finset.Icc (-(N:ℤ)) N ⊆ A ∪ B := by
    intro x hx
    obtain ⟨l,r⟩ := Finset.mem_Icc.mp hx
    apply mem_union.mpr
    by_cases h : 0 ≤ x
    · exact Or.inl (mem_image.mpr ⟨x.toNat,mem_range.mpr (by omega),by omega⟩)
    · exact Or.inr (mem_image.mpr ⟨(-x).toNat,mem_range.mpr (by omega),by omega⟩)
  apply (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hp i)).trans
  have H := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := g)
  have h0 : 0 ≤ ∑ x ∈ A ∩ B, g x := sum_nonneg fun i _ => hp i
  have ea : ∑ x ∈ A, g x = ∑ i ∈ range (N+1), g (i:ℤ) := by
    unfold A; rw [sum_image (by intro a ha b hb e; change (a:ℤ)=(b:ℤ) at e; omega)]
  have eb : ∑ x ∈ B, g x = ∑ i ∈ range (N+1), g (i:ℤ) := by
    unfold B; rw [sum_image (by intro a ha b hb e; change -(a:ℤ)=-(b:ℤ) at e; omega)]; simp only [he]
  linarith
lemma sym_total (g : ℕ → ℤ → ℝ) (hp : ∀ h x, 0 ≤ g h x) (hs : ∀ h x, g h (-x) = g h x)
    {C e : ℝ} (hc : 0 ≤ C) (he : 0 < e) (N H : ℕ)
    (hb : ∀ h ∈ Finset.Icc 1 H, (∑ i ∈ range (N+1), g h (i:ℤ)) ≤ C*(h:ℝ)^(-1/2+3*e)) :
    (∑ h ∈ Finset.Icc 1 H, ∑ x ∈ Finset.Icc (-(N:ℤ)) N, g h x) ≤ 4*C*(H:ℝ)^(1/2+3*e) := by
  apply (sum_le_sum fun i hi => (sym_sum (g i) (hp i) (hs i) N).trans
    (mul_le_mul_of_nonneg_left (hb i hi) (by norm_num : (0:ℝ) ≤ 2))).trans
  rw [← mul_sum,← mul_sum]
  linarith [mul_le_mul_of_nonneg_left (sum_powers he H) hc]
end ER

/-! Consolidated from HeightTransfer.lean; unreplayed downstream module. -/
open MeasureTheory Set Finset
namespace ER

lemma hit_bound (μ : Measure Path) (R : Realization μ) (x h : ℕ) (hh : 0 < h) :
    μ.real (hitEvent x h) ≤ (Measure.map Prod.snd R.joint).real (SP x h) := by
  letI : IsProbabilityMeasure R.joint := R.prob
  have H : (Prod.fst ⁻¹' hitEvent x h) ≤ᵐ[R.joint] (Prod.snd ⁻¹' SP x h) := by
    filter_upwards [R.follows_ae] with w hw
    rintro ⟨t,ht,htx,he⟩
    exact entails_SP hw.2 hw.1.1 hw.1.2 hh htx he
  have E := measure_mono_ae H
  unfold Measure.real
  have E1 : μ (hitEvent x h) = R.joint (Prod.fst ⁻¹' hitEvent x h) := by
    calc
      _ = (Measure.map Prod.fst R.joint) (hitEvent x h) :=
        congrArg (fun m : Measure Path => m (hitEvent x h)) R.marginal.symm
      _ = _ := Measure.map_apply measurable_fst (hit_meas ..)
  rw [E1,Measure.map_apply measurable_snd (SP_meas ..)]
  exact ENNReal.toReal_mono (measure_ne_top R.joint _) E

lemma hit_refl (μ : Measure Path) (R : Measure.map reflPath μ = μ) (x : ℤ) (h : ℕ) :
    μ.real (hitEvent (-x) h) = μ.real (hitEvent x h) := by
  have E : reflPath ⁻¹' hitEvent (-x) h = hitEvent x h := by
    ext f
    change (∃ t, 0 < t ∧ -f t = -x ∧ two (reflPath f) (t+1) (-x) h) ↔ _
    simp only [neg_inj,← two_refl]
    rfl
  unfold Measure.real
  conv_lhs => rw [← R,Measure.map_apply refl_meas (hit_meas _ _),E]

theorem actual_height (D : RowInput) (T : TothInput D) (BH : HoeffdingInput)
    (μ : Measure Path) [IsProbabilityMeasure μ] (R : Realization μ)
    {e : ℝ} (he : 0 < e) (he' : e < 1/8) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 0 < h → ∀ X : Finset ℕ,
      (∑ x ∈ X, μ.real (hitEvent (x:ℤ) h)) ≤ C*(h:ℝ)^(-1/2+3*e) := by
  letI : IsProbabilityMeasure R.joint := R.prob
  let ν := Measure.map Prod.snd R.joint
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  obtain ⟨C,hC,H⟩ := entrance_height D T BH ν R.fair he he'
  exact ⟨C,hC,fun h hh X => (Finset.sum_le_sum fun x _ => hit_bound μ R x h hh).trans (H h hh X)⟩

end ER
