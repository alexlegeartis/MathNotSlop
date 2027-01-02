import Disjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open MeasureTheory ProbabilityTheory Set MeasurableSpace
open scoped ENNReal
noncomputable section
namespace CFR
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (X : ℕ → Ω → ℝ)
lemma symmetric_sum (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hs : ∀ i, μ.map (fun ω => -X i ω) = μ.map (X i)) (s : Finset ℕ) :
    μ.map (fun ω => -(∑ i ∈ s,X i ω)) = μ.map (fun ω => ∑ i ∈ s,X i ω) := by
  let Y := fun ω (i : ↥s) => X i ω
  let Z := fun ω (i : ↥s) => -X i ω
  let F := fun a : ↥s → ℝ => ∑ i, a i
  have hyn := iIndepFun.precomp (Subtype.val_injective (p:=fun i => i ∈ s)) hi
  have hzn := hyn.comp (γ:=fun _ => ℝ) (fun _ x => -x) (fun _ => measurable_neg)
  have hy : Measurable Y := measurable_pi_lambda _ fun i => hm i
  have hz : Measurable Z := measurable_pi_lambda _ fun i => (hm i).neg
  have hf : Measurable F := Finset.measurable_fun_sum _ (fun _ _ => measurable_pi_apply _)
  have hmap : μ.map Z = μ.map Y := by
    have h1 := hyn.map_fun_eq_pi_map (fun i : ↥s => (hm i).aemeasurable)
    have h2 := hzn.map_fun_eq_pi_map (fun i : ↥s => ((measurable_neg.comp (hm i))).aemeasurable)
    exact h2.trans ((congrArg (fun g : ↥s → Measure ℝ => Measure.pi g)
      (funext fun i => hs i)).trans h1.symm)
  have H := congrArg (Measure.map F) hmap
  rw [Measure.map_map hf hz,Measure.map_map hf hy] at H
  have he (ω : Ω) : (∑ i : ↥s,X i ω) = ∑ i ∈ s,X i ω := by simpa using Finset.sum_attach s (fun i => X i ω)
  simpa only [Function.comp_def,F,Y,Z,Finset.sum_neg_distrib,he] using H

lemma levy_direct (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hs : ∀ i, μ.map (fun ω => -X i ω) = μ.map (X i)) (r : ℕ) (x : ℝ) :
    μ.real {ω | ∃ k ≤ r, x < S X k ω} ≤ 2 * μ.real {ω | x < S X r ω} := by
  classical
  let A := fun k => {ω | x < S X k ω} ∩ ⋂ l ∈ Finset.range k, {ω | S X l ω ≤ x}
  let D := fun k => {ω | 0 ≤ B X k r ω}
  let U := Finset.range (r+1)
  have ma (k : ℕ) : MeasurableSet[part X (Finset.range k : Set ℕ)] (A k) := by
    apply MeasurableSet.inter
    · exact part_sum_meas X (Finset.range k) measurableSet_Ioi
    apply MeasurableSet.iInter
    intro l
    apply MeasurableSet.iInter
    intro hl
    have sub : part X (Finset.range l : Set ℕ) ≤ part X (Finset.range k : Set ℕ) :=
      iSup₂_le fun i h => le_iSup₂_of_le i (Finset.range_mono (Finset.mem_range.mp hl).le h) le_rfl
    exact sub _ (part_sum_meas X (Finset.range l) measurableSet_Iic)
  have md (k : ℕ) : MeasurableSet[part X (Finset.Ico k r : Set ℕ)] (D k) :=
    part_sum_meas X (Finset.Ico k r) measurableSet_Ici
  have est (k : ℕ) : μ.real (A k) ≤ 2*μ.real (A k ∩ D k) := by
    have sym : μ.map (fun ω => -B X k r ω) = μ.map (B X k r) :=
      symmetric_sum X hm hi hs (Finset.Ico k r)
    have hE := congrArg (fun ν : Measure ℝ => ν (Ici 0)) sym
    change μ.map (fun ω => -B X k r ω) (Ici 0) = μ.map (B X k r) (Ici 0) at hE
    have mb : Measurable (fun ω => -B X k r ω) := measurable_neg.comp (B_meas X hm k r)
    rw [Measure.map_apply mb measurableSet_Ici,
      Measure.map_apply (B_meas X hm k r) measurableSet_Ici] at hE
    let E := (fun ω => -B X k r ω) ⁻¹' Ici 0
    have eq : μ.real E = μ.real (D k) := congrArg ENNReal.toReal hE
    have all : E ∪ D k = univ := by
      ext ω
      simp only [E,D,mem_union,mem_preimage,mem_Ici,mem_setOf_eq,mem_univ,iff_true]
      rcases le_total (B X k r ω) 0 with h|h
      · exact Or.inl (neg_nonneg.mpr h)
      · exact Or.inr h
    have bound := measureReal_union_le (μ:=μ) E (D k)
    rw [all,eq] at bound
    have one : μ.real univ = 1 := by simp [measureReal_def]
    rw [one] at bound
    have dis : Disjoint (Finset.range k : Set ℕ) (Finset.Ico k r : Set ℕ) := by
      apply Set.disjoint_left.mpr
      intro i h g
      exact (Finset.mem_range.mp h).not_ge (Finset.mem_Ico.mp g).1
    have t := indep_iSup_of_disjoint (fun i => (hm i).comap_le) hi.iIndep dis
    have he := (Indep_iff _ _ _).mp t _ _ (ma k) (md k)
    have ee : μ.real (A k ∩ D k) = μ.real (A k)*μ.real (D k) := by
      simp only [measureReal_def,he,ENNReal.toReal_mul]
    rw [ee]
    nlinarith [mul_le_mul_of_nonneg_left bound (measureReal_nonneg (μ:=μ) (s:=A k))]
  have dj : (↑U : Set ℕ).PairwiseDisjoint (fun k => A k ∩ D k) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro ω hi' hj'
    rcases hij.lt_or_gt with h|h
    · exact (not_lt_of_ge (show S X i ω ≤ x from mem_iInter₂.mp hj'.1.2 i (Finset.mem_range.mpr h))) (show x < S X i ω from hi'.1.1)
    · exact (not_lt_of_ge (show S X j ω ≤ x from mem_iInter₂.mp hi'.1.2 j (Finset.mem_range.mpr h))) (show x < S X j ω from hj'.1.1)
  have meas (k) (_ : k ∈ U) : MeasurableSet (A k ∩ D k) :=
    (part_le X hm _ _ (ma k)).inter (part_le X hm _ _ (md k))
  have cover : {ω | ∃ k ≤ r, x < S X k ω} ⊆ ⋃ k ∈ U, A k := by
    intro ω h
    change ∃ k, k ≤ r ∧ x < S X k ω at h
    obtain ⟨hk,hx⟩ := Nat.find_spec h
    refine mem_iUnion₂.mpr ⟨Nat.find h,Finset.mem_range.mpr (by omega),hx,?_⟩
    apply mem_iInter₂.mpr
    intro l hl
    exact le_of_not_gt fun h' => (Nat.find_min h (Finset.mem_range.mp hl))
      ⟨(Finset.mem_range.mp hl).le.trans hk,h'⟩
  have sub : (⋃ k ∈ U, A k ∩ D k) ⊆ {ω | x < S X r ω} := by
    intro ω h
    obtain ⟨k,hk,ha,hd⟩ := mem_iUnion₂.mp h
    change x < S X r ω
    rw [←S_add_B X k r (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) ω]
    exact lt_of_lt_of_le ha.1 (le_add_of_nonneg_right hd)
  calc
    _ ≤ μ.real (⋃ k ∈ U, A k) := measureReal_mono cover (measure_ne_top μ _)
    _ ≤ ∑ k ∈ U, μ.real (A k) := measureReal_biUnion_finset_le U A
    _ ≤ ∑ k ∈ U, 2*μ.real (A k ∩ D k) := Finset.sum_le_sum fun k _ => est k
    _ = 2*μ.real (⋃ k ∈ U, A k ∩ D k) := by rw [←Finset.mul_sum,measureReal_biUnion_finset dj meas (fun _ _=>measure_ne_top μ _)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono sub (measure_ne_top μ _)) (by norm_num)
end CFR
