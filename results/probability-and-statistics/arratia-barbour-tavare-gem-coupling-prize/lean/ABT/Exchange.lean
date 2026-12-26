import ABT.Cells

/-! Conditional equality for all bounded tests of the two successive discrete residuals. -/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace ABT

open scoped Classical

lemma pairwise_rect {s : Finset Ix} {R : Ix → Set Box} {m d : ℕ}
    (h : ∀ i ∈ s, ∀ p ∈ R i, k₀ m p = 2*i.1+d ∧ last m p = i.2) :
    Set.PairwiseDisjoint (↑s) R := by
  intro i hi j hj hij
  apply Set.disjoint_left.mpr
  intro p hp hq
  obtain ⟨a,b⟩ := h i hi p hp
  obtain ⟨c,d⟩ := h j hj p hq
  apply hij
  cases i; cases j
  simp only [Sigma.mk.injEq, heq_eq_eq]
  simp only at a b c d
  constructor <;> omega

lemma disjA (m : ℕ) : Set.PairwiseDisjoint (↑(cells m)) (A m) :=
  pairwise_rect (m := m) (d := 0) fun _ _ _ h ↦ labelA h
lemma disjB (m : ℕ) : Set.PairwiseDisjoint (↑(cells m)) (B m) :=
  pairwise_rect (m := m) (d := 1) fun _ _ _ h ↦ labelB h

lemma hit_meas (m : ℕ) : MeasurableSet (hit A m) ∧ MeasurableSet (hit B m) :=
  ⟨Finset.measurableSet_biUnion _ fun i _ ↦ meas_A m i,
   Finset.measurableSet_biUnion _ fun i _ ↦ meas_B m i⟩

lemma rect_int {m : ℕ} {S : ℕ → Ix → Set Box}
    (hs : ∀ i, MeasurableSet (S m i))
    (hd : Set.PairwiseDisjoint (↑(cells m)) (S m))
    (hw : ∀ i ∈ cells m, volume.real (S m i) = weight m i.1)
    {f : Box → ℝ} (hf : Integrable f) (g : Ix → ℝ)
    (hg : ∀ i ∈ cells m, ∀ p ∈ S m i, f p = g i) :
    (∫ p in hit S m, f p) = ∑ i ∈ cells m, weight m i.1 * g i := by
  rw [hit, integral_biUnion_finset _ (fun i _ ↦ hs i) hd (fun _ _ ↦ hf.integrableOn)]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [setIntegral_congr_fun (g := fun _ ↦ g i) (hs i) (fun p hp ↦ hg i hi p hp),
    setIntegral_const, smul_eq_mul, hw i hi]

lemma abs_int {α : Type*} [MeasureSpace α] [IsFiniteMeasure (volume : Measure α)]
    {f : α → ℝ} (hf : Measurable f) (h : ∀ x, |f x| ≤ 1) : Integrable f :=
  bounded hf 1 h

lemma pair_int (b : Bool) (m : ℕ) (e : ℝ) {f : ℕ × ℕ → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    Integrable (fun p ↦ f (mid b m e p, last m p)) :=
  abs_int ((measurable_of_countable f).comp
    (show Measurable (fun p ↦ (mid b m e p, last m p)) by fun_prop)) (fun _ ↦ hf _)

lemma mid_A {m : ℕ} {e : ℝ} (hg : Good m e) {p : Box} (ha : p ∈ hit A m) :
    mid true m e p = k₀ m p + 1 := by simp [mid, hg, ha]
lemma mid_B {m : ℕ} {e : ℝ} (hg : Good m e) {p : Box} (hb : p ∈ hit B m) :
    mid true m e p = k₀ m p - 1 := by
  have ha : p ∉ hit A m := fun h ↦ excl h hb
  simp [mid, hg, ha, hb]

/-- No assumptions on the history are required, including the starting error. -/
theorem pair_law (m : ℕ) (e : ℝ) {f : ℕ × ℕ → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    (∫ p, f (mid true m e p, last m p)) = ∫ p, f (k₀ m p, last m p) := by
  by_cases hg : Good m e
  swap
  · simp [mid, hg]
  let d := fun p ↦ f (mid true m e p, last m p) - f (k₀ m p, last m p)
  have i₁ := pair_int true m e hf
  have i₀ := pair_int false m e hf
  simp only [mid_false] at i₀
  have id : Integrable d := i₁.sub i₀
  rw [← sub_eq_zero, ← integral_sub i₁ i₀]
  change (∫ p, d p) = 0
  let D := fun i : Ix ↦ f (2*i.1+1, i.2) - f (2*i.1, i.2)
  obtain ⟨ha,hb⟩ := hit_meas m
  rw [← integral_add_compl (ha.union hb) id,
    setIntegral_union (Set.disjoint_left.mpr fun _ a b ↦ excl a b) hb id.integrableOn id.integrableOn,
    rect_int (meas_A m) (disjA m) (fun _ hi ↦ (weights hg.1 hi).1) id D (by
      intro i hi p hp
      have h := mid_A hg (hit_iff.mpr ⟨i,hi,hp⟩)
      simp only [D, d, h, (labelA hp).1, (labelA hp).2]),
    rect_int (meas_B m) (disjB m) (fun _ hi ↦ (weights hg.1 hi).2) id (fun i ↦ -D i) (by
      intro i hi p hp
      have h := mid_B hg (hit_iff.mpr ⟨i,hi,hp⟩)
      simp [D, d, h, (labelB hp).1, (labelB hp).2]),
    setIntegral_congr_fun (g := fun _ ↦ 0) (ha.union hb).compl (by
      intro p hp
      obtain ⟨a,b⟩ := not_or.mp hp
      simp [d,mid,hg,a,b])]
  simp [sum_neg_distrib]

lemma mass_A {m : ℕ} (hm : 10000 ≤ m) : 0.0000000016 ≤ volume.real (hit A m) := by
  rw [hit, measureReal_biUnion_finset (disjA m) (fun i _ ↦ meas_A m i),
    sum_congr rfl (fun i hi ↦ (weights hm hi).1), cells, Finset.sum_sigma]
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  calc
    _ ≤ ∑ _j ∈ K m, (0.0000004 : ℝ)/m := by
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ mp]
      linarith [card_K hm]
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      have hk := (indexK hm hj).1
      have hp : (1:ℝ) ≤ (↑(2*j:ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2*j by omega)
      simp only [weight, sum_const, nsmul_eq_mul]
      field_simp
      linarith [card_L hk]

end ABT
