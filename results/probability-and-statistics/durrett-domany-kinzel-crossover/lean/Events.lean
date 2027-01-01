import IID
namespace DK
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
noncomputable def P (p : Params) (E : Set Omega) : ℝ := (law p).real E
lemma P_nn (p : Params) (E : Set Omega) : 0 ≤ P p E := ENNReal.toReal_nonneg
lemma P_mono (p : Params) {E F : Set Omega} (h : E ⊆ F) : P p E ≤ P p F :=
 measureReal_mono h
lemma P_univ (p : Params) : P p univ = 1 := by simp [P]
lemma P_empty (p : Params) : P p ∅ = 0 := by simp [P]
lemma P_le_one (p : Params) (E : Set Omega) : P p E ≤ 1 :=
 (P_mono p (subset_univ _)).trans_eq (P_univ p)
lemma P_union_le (p : Params) (E F : Set Omega) : P p (E∪F) ≤ P p E+P p F :=
 measureReal_union_le E F
lemma P_finite_union_le {α : Type*} (p : Params) (s : Finset α) (E : α→Set Omega) :
 P p (⋃ i ∈ s,E i) ≤ ∑ i ∈ s, P p (E i) := by
 classical
 induction s using Finset.induction_on with
 | empty => simp [P]
 | @insert x s hx ih =>
   rw [Finset.sum_insert hx,Finset.set_biUnion_insert]
   exact (P_union_le p _ _).trans (add_le_add le_rfl ih)
lemma P_partition {α : Type*} (p : Params) (s : Finset α)
 (E : α→Set Omega) (hd : PairwiseDisjoint (↑s) E)
 (hm : ∀ i∈s, MeasurableSet (E i)) :
 P p (⋃ i∈s,E i) = ∑ i∈s,P p (E i) :=
 measureReal_biUnion_finset hd hm
lemma P_inter {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
 (p : Params) (f : Omega→α) (g : Omega→β) (I J : Finset ℕ)
 (hf : Measurable f) (hg : Measurable g)
 (hdf : depends I f) (hdg : depends J g) (hd : Disjoint I J)
 (A : Set α) (B : Set β) (ha : MeasurableSet A) (hb : MeasurableSet B) :
 P p (f⁻¹'A ∩ g⁻¹'B) = P p (f⁻¹'A) * P p (g⁻¹'B) := by
 unfold P; simp only [measureReal_def]
 rw [(independent_dep p I J hd f g hf hg hdf hdg).measure_inter_preimage_eq_mul _ _ ha hb,
     ENNReal.toReal_mul]
lemma P_shift (p : Params) (s : ℕ) (x : ℤ) (E : Set Omega) (he : MeasurableSet E) :
 P p ((fun ω : Omega => fun n k => ω (s+n) (x+k)) ⁻¹' E) = P p E := by
 unfold P
 simp only [measureReal_def]
 rw [← Measure.map_apply (by fun_prop) he,shift_map]
lemma P_one_row (p : Params) (s : ℕ) (E : Set Rows) (he : MeasurableSet E) :
 P p ((fun ω : Omega => ω s) ⁻¹' E) = (rows p).real E := by
 unfold P; simp only [measureReal_def]
 rw [← row_map p s, Measure.map_apply (show Measurable (fun ω : Omega => ω s) from measurable_pi_apply s) he]
lemma P_one_cell (p : Params) (s : ℕ) (x : ℤ) (E : Set Cell) (he : MeasurableSet E) :
 P p ((fun ω : Omega => ω s x) ⁻¹' E) = (cell p).real E := by
 change P p ((fun ω : Omega => ω s) ⁻¹' ((fun r : Rows => r x) ⁻¹' E)) = _
 rw [P_one_row p s _ ((show Measurable (fun r : Rows => r x) from measurable_pi_apply x) he)]
 simp only [measureReal_def]
 rw [← cell_map p x,Measure.map_apply (show Measurable (fun r : Rows => r x) from measurable_pi_apply x) he]
lemma P_two_cells (p : Params) (s : ℕ) {x y : ℤ} (h : x≠y)
 (E F : Set Cell) (he : MeasurableSet E) (hf : MeasurableSet F) :
 P p {ω | ω s x ∈ E ∧ ω s y ∈ F} = (cell p).real E*(cell p).real F := by
 change P p ((fun ω : Omega => ω s) ⁻¹' ((fun r : Rows => (r x,r y)) ⁻¹' (E×ˢF))) = _
 rw [P_one_row p s _ ((by fun_prop : Measurable (fun r : Rows => (r x,r y))) (he.prod hf))]
 simp only [measureReal_def]
 have A := Measure.map_apply (μ:=rows p) (show Measurable (fun r : Rows => (r x,r y)) by fun_prop) (he.prod hf)
 rw [cell_pair_map p h,Measure.prod_prod] at A
 rw [← A,ENNReal.toReal_mul]
lemma future_independent {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
 (p : Params) (s t : ℕ) (f : Omega→α) (hf : Measurable f)
 (hdf : depends (Finset.range s) f) (E : Set Omega)
 (he : MeasurableSet E) (hde : depends (Finset.Ico s (s+t)) (fun ω => decide (ω∈E)))
 (a : α) : P p ({ω|f ω=a}∩E)=P p {ω|f ω=a}*P p E := by
 classical
 have hE : Measurable (fun ω=>decide (ω∈E)) := by
   apply measurable_to_countable'
   intro b; cases b
   · rw [show (fun ω : Omega=>decide (ω∈E)) ⁻¹' {false} = Eᶜ by ext ω; simp]; exact he.compl
   · rw [show (fun ω : Omega=>decide (ω∈E)) ⁻¹' {true} = E by ext ω; simp]; exact he
 have hd : Disjoint (Finset.range s) (Finset.Ico s (s+t)) := by
   apply Finset.disjoint_left.mpr
   intro i hi hj
   have h1 := Finset.mem_range.mp hi
   have h2 := (Finset.mem_Ico.mp hj).1
   omega
 have A := P_inter p f (fun ω=>decide (ω∈E)) _ _ hf hE hdf hde hd {a} {true}
   (measurableSet_singleton _) (measurableSet_singleton _)
 have e : (fun ω : Omega=>decide (ω∈E)) ⁻¹' {true} = E := by ext ω; simp
 rw [e] at A
 exact A
lemma P_cases {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
 (p : Params) (s t : ℕ) (X : Omega→α) (S : Finset α)
 (hm : Measurable X) (hdep : depends (Finset.range s) X) (hs : ∀ ω,X ω∈S)
 (E : α→Set Omega) (he : ∀ a, MeasurableSet (E a))
 (hde : ∀ a, depends (Finset.Ico s (s+t)) (fun ω=>decide (ω∈E a))) :
 P p {ω|ω∈E (X ω)} = ∑ a∈S, P p {ω|X ω=a} * P p (E a) := by
 rw [show {ω|ω∈E (X ω)} = ⋃ a∈S, {ω|X ω=a}∩E a by
   ext ω; simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff]; constructor
   · intro h; exact ⟨X ω,hs ω,rfl,h⟩
   · rintro ⟨a,ha,e,h⟩; simpa [e] using h]
 rw [P_partition]
 · apply Finset.sum_congr rfl
   intro a _
   exact future_independent p s t X hm hdep (E a) (he a) (hde a) a
 · intro a _ b _ hab
   apply Set.disjoint_left.mpr
   rintro ω ⟨ha,_⟩ ⟨hb,_⟩
   exact hab (ha.symm.trans hb)
 · intro a _
   exact (hm (measurableSet_singleton a)).inter (he a)
end DK
