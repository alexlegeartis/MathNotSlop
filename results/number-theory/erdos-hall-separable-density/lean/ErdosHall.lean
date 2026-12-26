import ErdosHall.Central

/-!
The density question of Erdős and Hall (1978, pp. 481–482).
The principal declaration is `ErdosHall.separable_isLittleO`.
-/
open Finset Filter Topology Real
noncomputable section
namespace ErdosHall

open scoped Classical

lemma initial_bound (N M : ℕ) :
    mean N (fun n => mark (n ≤ M)) ≤ (M:ℝ) / N := by
  unfold mean
  rw [mark_sum (Icc 1 N) (fun n => n ≤ M)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  have he : (Icc 1 N).filter (· ≤ M) ⊆ Icc 1 M :=
    fun n hn => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩
  simpa [Nat.card_Icc] using card_le_card he

lemma count_mean (N : ℕ) : (A N : ℝ) / N = mean N (fun n => mark (Separable n)) := by
  unfold mean A
  rw [mark_sum (Icc 1 N) Separable]

/-- The exceptional proportion tends to zero, with no restriction on the partner. -/
theorem separable_density :
    Tendsto (fun N : ℕ => (A N : ℝ) / N) atTop (𝓝 0) := by
  obtain ⟨d⟩ := scale_exists
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun N => ha.trans_le (by positivity)
  intro ε he
  have hδ : 0 < ε/4 := by linarith
  obtain ⟨P,hP,hsmall⟩ := (d.triples (by norm_num : (0:ℝ)<1)).transfer _ hδ
  obtain ⟨M,_,hclose⟩ := (d.triples (d.tol_pos hP)).transfer _ hδ
  have hinit := (tendsto_const_nhds (x := (↑(2*P) : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hsmall,hclose,balanced_rare (2*P*P) _ hδ,
    hinit.eventually (gt_mem_nhds hδ)] with N hs hc hb hi
  let F (n : ℕ) := mark (¬ ∃ a : ℕ, 0 < a ∧ a ≤ P ∧ a ∣ n ∧ d.Triple 1 a)
  let G (n : ℕ) := mark (¬ ∃ a : ℕ, 0 < a ∧ a ≤ M ∧ a ∣ n ∧ d.Triple (d.tol P) a)
  let H (n : ℕ) := mark (Balanced (2*P*P) n)
  let J (n : ℕ) := mark (n ≤ 2*P)
  rw [count_mean]
  apply lt_of_le_of_lt (b := mean N F + mean N G + mean N H + mean N J)
  · unfold mean
    rw [← add_div,← add_div,← add_div,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro n _
    have hF : 0 ≤ F n := mark_nonneg _
    have hG : 0 ≤ G n := mark_nonneg _
    have hH : 0 ≤ H n := mark_nonneg _
    have hJ : 0 ≤ J n := mark_nonneg _
    by_cases hn : Separable n
    · rw [mark_yes hn]
      by_cases hj : n ≤ 2*P
      · have : J n = 1 := mark_yes hj
        linarith
      by_cases hf : ∃ a : ℕ, 0 < a ∧ a ≤ P ∧ a ∣ n ∧ d.Triple 1 a
      · by_cases hg : ∃ a : ℕ, 0 < a ∧ a ≤ M ∧ a ∣ n ∧ d.Triple (d.tol P) a
        · obtain ⟨a,_,_,ha,ht⟩ := hg
          have : H n = 1 := mark_yes (d.consequence hP (by omega) hf (ht.dvd ha) hn)
          linarith
        have : G n = 1 := mark_yes hg
        linarith
      have : F n = 1 := mark_yes hf
      linarith
    rw [mark_no hn]
    linarith
  change mean N F ≤ ε/4 at hs
  change mean N G ≤ ε/4 at hc
  change mean N H ≤ ε/4 at hb
  have hj : mean N J < ε/4 := (initial_bound N (2*P)).trans_lt hi
  linarith

/-- The integer-cutoff form. -/
theorem separable_isLittleO_nat :
    (fun N : ℕ => (A N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ)) := by
  refine (Asymptotics.isLittleO_iff_tendsto ?_).mpr separable_density
  intro N h
  have : N = 0 := by exact_mod_cast h
  simp [this,A]

/-- Erdős–Hall's counting function on real cutoffs, counting positive integers ≤ x. -/
def count (x : ℝ) : ℝ := A ⌊x⌋₊

/-- **Erdős–Hall (1978)**. Separable positive integers have density zero. -/
theorem separable_isLittleO : count =o[atTop] (fun x : ℝ => x) := by
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have he := (separable_density.comp (tendsto_nat_floor_atTop (α := ℝ))).eventually
    (gt_mem_nhds hε)
  filter_upwards [he,eventually_ge_atTop (1:ℝ)] with x hx h
  have hf : 0 < (⌊x⌋₊ : ℝ) := by
    exact_mod_cast (Nat.le_floor (by simpa using h) : 1 ≤ ⌊x⌋₊)
  change (A ⌊x⌋₊ : ℝ) / ⌊x⌋₊ < ε at hx
  unfold count
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by linarith)]
  exact ((div_lt_iff₀ hf).mp hx).le.trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) hε.le)

end ErdosHall

#print axioms ErdosHall.separable_density
#print axioms ErdosHall.separable_isLittleO_nat
#print axioms ErdosHall.separable_isLittleO
