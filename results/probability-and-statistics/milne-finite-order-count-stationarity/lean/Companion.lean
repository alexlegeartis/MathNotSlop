import Marginal

namespace MFC
open scoped BigOperators ENNReal Matrix
open MeasureTheory Set Matrix
noncomputable section

abbrev Counts (m q:ℕ) := Fin m→Fin q→ℝ≥0∞

def joinCounts {n q:ℕ} (X:Counts 1 q × Counts n q) : Counts (n+1) q :=
  Fin.cons (X.1 0) X.2

def firstCounts {n q:ℕ} (X:Counts (n+1) q) : Counts 1 q := fun _=>X 0
def restCounts {n q:ℕ} (X:Counts (n+1) q) : Counts n q := fun j=>X j.succ

lemma appendMap_meas (n:ℕ) :
    Measurable (fun X:Configuration 1 × Configuration n=>(Fin.cons (X.1 0) X.2 : Configuration (n+1))) := by
  apply measurable_pi_lambda
  intro j
  refine Fin.cases ?_ (fun j=>?_) j
  · simpa [Function.comp_def] using (measurable_pi_apply (0:Fin 1)).comp measurable_fst
  · simpa [Function.comp_def] using (measurable_pi_apply j).comp measurable_snd

lemma joinCounts_meas (n q:ℕ) : Measurable (@joinCounts n q) := by
  apply measurable_pi_lambda
  intro j
  refine Fin.cases ?_ (fun j=>?_) j
  · simpa [joinCounts,Function.comp_def] using (measurable_pi_apply (0:Fin 1)).comp measurable_fst
  · simpa [joinCounts,Function.comp_def] using (measurable_pi_apply j).comp measurable_snd

lemma jointLaw_append {n q:ℕ} (P:Process 1) (R:Process n)
    (hP:PointLaw P) (hR:PointLaw R) (A:Fin q→Set ℝ) (hA:∀r,MeasurableSet (A r)) :
    jointLaw (appendLaw P R) A=Measure.map joinCounts ((jointLaw P A).prod (jointLaw R A)) := by
  letI : IsProbabilityMeasure P:=hP.1
  letI : IsProbabilityMeasure R:=hR.1
  unfold jointLaw appendLaw
  rw [Measure.map_map (evalCounts_meas A hA) (appendMap_meas n),
    Measure.map_prod_map P R (evalCounts_meas A hA) (evalCounts_meas A hA),
    Measure.map_map (joinCounts_meas n q) ((evalCounts_meas A hA).prodMap (evalCounts_meas A hA))]
  congr 1
  funext X j r
  refine Fin.cases ?_ (fun j=>?_) j <;> rfl

lemma first_join {n q:ℕ} : (@firstCounts n q) ∘ (@joinCounts n q)=Prod.fst := by
  funext X j r
  have E:j=0:=Subsingleton.elim _ _
  subst j
  rfl

lemma rest_join {n q:ℕ} : (@restCounts n q) ∘ (@joinCounts n q)=Prod.snd := by
  funext X j r
  rfl

lemma firstCounts_meas (n q:ℕ) : Measurable (@firstCounts n q) := by
  apply measurable_pi_lambda
  intro _
  exact measurable_pi_apply 0

lemma restCounts_meas (n q:ℕ) : Measurable (@restCounts n q) := by
  apply measurable_pi_lambda
  intro j
  exact measurable_pi_apply j.succ

lemma jointLaw_prob {m q:ℕ} (P:Process m) (hP:PointLaw P)
    (A:Fin q→Set ℝ) (hA:∀r,MeasurableSet (A r)) : IsProbabilityMeasure (jointLaw P A) := by
  letI := hP.1
  exact Measure.isProbabilityMeasure_map (evalCounts_meas A hA).aemeasurable

lemma jointLaw_append_first {n q:ℕ} (P:Process 1) (R:Process n)
    (hP:PointLaw P) (hR:PointLaw R) (A:Fin q→Set ℝ) (hA:∀r,MeasurableSet (A r)) :
    Measure.map firstCounts (jointLaw (appendLaw P R) A)=jointLaw P A := by
  letI:=jointLaw_prob P hP A hA
  letI:=jointLaw_prob R hR A hA
  rw [jointLaw_append P R hP hR A hA,
    Measure.map_map (firstCounts_meas n q) (joinCounts_meas n q),first_join,Measure.map_fst_prod]
  simp

lemma jointLaw_append_rest {n q:ℕ} (P:Process 1) (R:Process n)
    (hP:PointLaw P) (hR:PointLaw R) (A:Fin q→Set ℝ) (hA:∀r,MeasurableSet (A r)) :
    Measure.map restCounts (jointLaw (appendLaw P R) A)=jointLaw R A := by
  letI:=jointLaw_prob P hP A hA
  letI:=jointLaw_prob R hR A hA
  rw [jointLaw_append P R hP hR A hA,
    Measure.map_map (restCounts_meas n q) (joinCounts_meas n q),rest_join,Measure.map_snd_prod]
  simp

lemma appended_law_iff {n q:ℕ} (P Q:Process 1) (R:Process n)
    (hP:PointLaw P) (hQ:PointLaw Q) (hR:PointLaw R)
    (A B:Fin q→Set ℝ) (hA:∀r,MeasurableSet (A r)) (hB:∀r,MeasurableSet (B r)) :
    jointLaw (appendLaw P R) A=jointLaw (appendLaw Q R) B ↔
      jointLaw P A=jointLaw Q B ∧ jointLaw R A=jointLaw R B := by
  constructor
  · intro H
    constructor
    · rw [← jointLaw_append_first P R hP hR A hA,
        ← jointLaw_append_first Q R hQ hR B hB,H]
    · rw [← jointLaw_append_rest P R hP hR A hA,
        ← jointLaw_append_rest Q R hQ hR B hB,H]
  · rintro ⟨H1,H2⟩
    rw [jointLaw_append P R hP hR A hA,jointLaw_append Q R hQ hR B hB,H1,H2]

/-- Every m=n+1, including n=0, retains the full order hierarchy by
    independent append. Actual projection recovers the first-coordinate counts. -/
theorem fixed_marks (C:ClusterInput) (F:FddInput) (AP:AppendInput) (p n:ℕ) :
    ∃ P Q:Process (n+1),PointLaw P ∧ PointLaw Q ∧ FiniteIntensity P ∧
      FiniteIntensity Q ∧ InfiniteDiv P ∧ InfiniteDiv Q ∧
      EqualOrder p P Q ∧ StrictStationary Q ∧ Stationary p P ∧ ¬Stationary (p+1) P := by
  obtain ⟨P,Q,HP,HQ,E,SQ,SP,HF⟩:=scalar_separation C F p
  obtain ⟨R,hR,HRf,HRd,SR,HRm,HRind,APcl⟩:=AP n
  obtain ⟨hP,PF,PD⟩:=APcl P HP.point HP.finite HP.div
  obtain ⟨hQ,QF,QD⟩:=APcl Q HQ.point HQ.finite HQ.div
  have E':EqualOrder p (appendLaw P R) (appendLaw Q R):=by
    intro A hA
    exact (appended_law_iff P Q R HP.point HQ.point hR A A hA hA).mpr ⟨E A hA,rfl⟩
  have S':StrictStationary (appendLaw Q R):=by
    intro q A hA t
    exact (appended_law_iff Q Q R HQ.point HQ.point hR A (shifted A t)
      hA (shifted_meas A hA t)).mpr ⟨SQ q A hA t, SR q A hA t⟩
  refine ⟨appendLaw P R,appendLaw Q R,hP,hQ,PF,QF,PD,QD,E',S',
    eqOrder_stationary E' (S' p),?_⟩
  intro bad
  apply HF
  intro A hA t
  exact ((appended_law_iff P P R HP.point HP.point hR A (shifted A t)
    hA (shifted_meas A hA t)).mp (bad A hA t)).1

/-- All smaller orders are genuine joint laws, obtained by padding with
    empty sets and then projecting the original count laws. -/
def padSets {q p:ℕ} (A:Fin q→Set ℝ) (r:Fin p) : Set ℝ :=
  if h:r.val<q then A ⟨r.val,h⟩ else ∅

lemma pad_meas {q p:ℕ} (A:Fin q→Set ℝ) (hA:∀r,MeasurableSet (A r)) :
    ∀ r:Fin p,MeasurableSet (padSets A r):=by
  intro r
  unfold padSets
  split
  · exact hA _
  · exact MeasurableSet.empty

def restrictCounts {m q p:ℕ} (H:q≤p) (u:Counts m p) : Counts m q :=
  fun j r=>u j (Fin.castLE H r)

lemma restrict_meas {m q p:ℕ} (H:q≤p) : Measurable (@restrictCounts m q p H) := by
  apply measurable_pi_lambda
  intro j
  apply measurable_pi_lambda
  intro r
  exact (measurable_pi_apply (Fin.castLE H r)).comp (measurable_pi_apply j)

lemma joint_pad {m q p:ℕ} (H:q≤p) (P:Process m)
    (A:Fin q→Set ℝ) (hA:∀r,MeasurableSet (A r)) :
    Measure.map (restrictCounts H) (jointLaw P (padSets (p:=p) A))=jointLaw P A := by
  unfold jointLaw
  rw [Measure.map_map (restrict_meas H) (evalCounts_meas (padSets A) (pad_meas A hA))]
  congr 1
  funext N j r
  simp [restrictCounts,evalCounts,padSets,r.isLt]

lemma lower_equal {m q p:ℕ} {P Q:Process m} (H:q≤p) (E:EqualOrder p P Q) :
    EqualOrder q P Q := by
  intro A hA
  rw [← joint_pad H P A hA,← joint_pad H Q A hA,E (padSets A) (pad_meas A hA)]

lemma no_simultaneous_mark_simple {m:ℕ} {P:Process m} (H:SimpleLaw P) :
    MarkSimpleLaw P := by
  filter_upwards [H] with N hN
  intro j x
  exact le_trans (Finset.single_le_sum (f:=fun i:Fin m=>N i {x}) (fun _ _=>zero_le) (Finset.mem_univ j)) (hN x)

/-- Every union of mark slices has void probability determined by the
    m-set joint law. This checks the precise marked-space reduction. -/
lemma void_of_mcount {m:ℕ} {P Q:Process m} {A B:Fin m→Set ℝ}
    (hA:∀r,MeasurableSet (A r)) (hB:∀r,MeasurableSet (B r))
    (E:jointLaw P A=jointLaw Q B) : voidLaw P A=voidLaw Q B := by
  let S:Set (Counts m m):={u|∀ j,u j j=0}
  have hS:MeasurableSet S:=by
    unfold S
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun j=>
      measurableSet_eq_fun ((measurable_pi_apply j).comp (measurable_pi_apply j)) measurable_const
  have H:=congrArg (fun μ:Measure (Counts m m)=>μ S) E
  simp only [jointLaw,Measure.map_apply (evalCounts_meas A hA) hS,
    Measure.map_apply (evalCounts_meas B hB) hS] at H
  exact H

theorem marked_order_cap (Av:AvoidanceInput) {m:ℕ} {P:Process m}
    (hP:PointLaw P) (hS:MarkSimpleLaw P) (H:Stationary m P) :
    StrictStationary P := by
  intro q A hA t
  apply Av m P P hP hP hS hS t _ q A hA
  intro B hB _
  exact void_of_mcount hB (shifted_meas B hB t) (H B hB t)

end
end MFC

