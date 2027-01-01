import Witness
import Coupling

open BigOperators MeasureTheory Set Filter
namespace JuilletDiamond
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Identify the exact four stochastic-order laws as the square's corner
laws, including the coincident atoms at A. -/
def S0 : Measure ℝ := TwoLaw 0 1
def S1 : Measure ℝ := TwoLaw (3/2) (3/2)
def S2 : Measure ℝ := TwoLaw 0 3
def S3 : Measure ℝ := TwoLaw 2 3
def M0 : Measure ℝ := mixLaw 0 1
def M1 : Measure ℝ := mixLaw 1 1
def M2 : Measure ℝ := mixLaw 0 4
def M3 : Measure ℝ := mixLaw 1 4

theorem S0_eq : S0 = atomicLaw so (fun _ => 1/2) := by
  unfold S0 TwoLaw
  congr 1
  funext i; fin_cases i <;> norm_num [so]
theorem S2_eq : S2 = atomicLaw sb (fun _ => 1/2) := by
  unfold S2 TwoLaw
  congr 1
  funext i; fin_cases i <;> norm_num [sb]
theorem S3_eq : S3 = atomicLaw sz (fun _ => 1/2) := by
  unfold S3 TwoLaw
  congr 1
  funext i; fin_cases i <;> norm_num [sz]
theorem S1_eq : S1 = atomicLaw sa (fun _ => 1) := by
  apply Measure.ext
  intro E hE
  unfold S1 TwoLaw
  rw [atomicLaw_apply _ _ (fun _ => by norm_num) hE, atomicLaw_apply _ _ (fun _ => by norm_num) hE]
  congr 1
  simp [Fin.sum_univ_two, Fin.sum_univ_one, sa]
  by_cases h : (3/2 : ℝ) ∈ E <;> simp [h] <;> norm_num

theorem M0_eq : M0 = atomicLaw mo po := by
  unfold M0 mixLaw
  congr 1
  · funext i
    fin_cases i <;> simp (disch := decide) [mixVal,mo]
  · funext i
    fin_cases i <;> norm_num [fullW,shadowW,qlow,qhigh,thetaNeg,thetaPos,po] <;> simp (disch := decide) <;> norm_num

theorem M2_eq : M2 = atomicLaw mb pb := by
  unfold M2 mixLaw
  congr 1
  · funext i
    fin_cases i <;> simp (disch := decide) [mixVal,mb]
  · funext i
    fin_cases i <;> norm_num [fullW,shadowW,qlow,qhigh,thetaNeg,thetaPos,pb] <;> simp (disch := decide) <;> norm_num

theorem M3_eq : M3 = atomicLaw mz pz := by
  unfold M3 mixLaw
  congr 1
  · funext i
    fin_cases i <;> simp (disch := decide) [mixVal,mz]
  · funext i
    fin_cases i <;> norm_num [fullW,shadowW,qlow,qhigh,thetaNeg,thetaPos,pz] <;> simp (disch := decide) <;> norm_num

theorem M1_eq : M1 = atomicLaw ma pa := by
  apply Measure.ext
  intro E hE
  unfold M1 mixLaw
  rw [atomicLaw_apply _ _ (mix_weights_nonneg (by norm_num) (by norm_num)) hE,
    atomicLaw_apply _ _ (fun _ => by norm_num [pa]) hE]
  congr 1
  norm_num [Fin.sum_univ_three, Fin.sum_univ_two, mixVal, ma, pa,
    fullW, shadowW, qlow, qhigh, thetaNeg, thetaPos]
  by_cases hn : (-1:ℝ) ∈ E <;> by_cases hp : (1:ℝ) ∈ E <;> simp [hn,hp] <;> norm_num

theorem S_corners :
    TwoLaw (lower 0 0) (upper 0 0) = S0 ∧
    TwoLaw (lower 1 0) (upper 1 0) = S1 ∧
    TwoLaw (lower 0 1) (upper 0 1) = S2 ∧
    TwoLaw (lower 1 1) (upper 1 1) = S3 := by
  rcases stochastic_square_corners with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  simp [h0,h1,h2,h3,h4,h5,h6,h7,S0,S1,S2,S3]

theorem M_corners : DCSquare 0 0 = M0 ∧ DCSquare 1 0 = M1 ∧
    DCSquare 0 1 = M2 ∧ DCSquare 1 1 = M3 := by
  norm_num [DCSquare,M0,M1,M2,M3]

theorem po_nonneg : ∀ i, 0 ≤ po i := by
  intro i; unfold po; split <;> norm_num
theorem pa_nonneg : ∀ i, 0 ≤ pa i := by intro i; norm_num [pa]
theorem pb_nonneg : ∀ i, 0 ≤ pb i := by
  intro i
  fin_cases i <;> norm_num [pb] <;> simp (disch := decide) <;> norm_num
theorem pz_nonneg : ∀ i, 0 ≤ pz i := by
  intro i
  fin_cases i <;> norm_num [pz] <;> simp (disch := decide) <;> norm_num
theorem po_sum : ∑ i, po i = 1 := by
  norm_num [po, Fin.sum_univ_three]; simp (disch := decide); norm_num
theorem pa_sum : ∑ i, pa i = 1 := by norm_num [pa, Fin.sum_univ_two]
theorem pb_sum : ∑ i, pb i = 1 := by
  norm_num [pb, Fin.sum_univ_three]; simp (disch := decide); norm_num
theorem pz_sum : ∑ i, pz i = 1 := by
  norm_num [pz, Fin.sum_univ_three]; simp (disch := decide); norm_num

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {I : Type} [Fintype I]

/-- Recover all the exact masses of a random variable from its pushforward
law. In particular no finite-sample-space assumption is needed. -/
theorem law_pointmass (X : Ω → ℝ) (hX : Measurable X)
    (v : I → ℝ) (w : I → ℝ) (hn : ∀ i, 0 ≤ w i) (hi : Function.Injective v)
    (hL : Measure.map X μ = atomicLaw v w) (i : I) :
    μ.real {ω | X ω = v i} = w i := by
  change (μ (X ⁻¹' {v i})).toReal = w i
  rw [← Measure.map_apply hX (measurableSet_singleton _), hL]
  exact atomicLaw_singleton v w hn hi i

def AtomPartition.ofLaw [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X)
    (v : I → ℝ) (w : I → ℝ) (hn : ∀ i, 0 ≤ w i) (hi : Function.Injective v)
    (ht : ∑ i, w i = 1) (hL : Measure.map X μ = atomicLaw v w) :
    AtomPartition I μ v :=
  AtomPartition.ofPointMasses X hX hi (by simp_rw [law_pointmass X hX v w hn hi hL]; exact ht)

theorem AtomPartition.map_eq_atomicLaw [IsFiniteMeasure μ] {v : I → ℝ}
    (T : AtomPartition I μ v) (w : I → ℝ) (hn : ∀ i, 0 ≤ w i)
    (hm : ∀ i, μ.real (T.atom i) = w i) :
    Measure.map T.X μ = atomicLaw v w := by
  classical
  apply Measure.ext
  intro E hE
  rw [Measure.map_apply T.measurable_X hE, atomicLaw_apply v w hn hE]
  have h := T.sum_inter (hE.preimage T.measurable_X)
  have heq : ∑ i, μ.real (T.X ⁻¹' E ∩ T.atom i) =
      ∑ i, if v i ∈ E then w i else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hmem : v i ∈ E
    · have he : T.X ⁻¹' E ∩ T.atom i = T.atom i := by
        ext ω
        simp only [mem_inter_iff, mem_preimage, AtomPartition.atom, mem_setOf_eq, and_iff_right_iff_imp]
        intro hi
        rwa [hi]
      rw [he,hm,if_pos hmem]
    · have he : T.X ⁻¹' E ∩ T.atom i = ∅ := by
        ext ω
        simp only [mem_inter_iff, mem_preimage, AtomPartition.atom, mem_setOf_eq, mem_empty_iff_false]
        constructor
        · rintro ⟨he,hi⟩
          exact hmem (hi ▸ he)
        · exact False.elim
      simp [he,hmem]
  rw [← heq, h, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]

/-- Juillet's Markov conditional independence property for a chain of
three times, written as the conditional probability identity on all
Borel past/future events and every present atom. This is necessary for
the usual conditional-law definition; at the finite middle law it is
equivalent to conditional independence. -/
def MarkovChainReal (μ : Measure Ω) (X Y Z : Ω → ℝ) : Prop :=
  ∀ (E F : Set ℝ) (a : ℝ), MeasurableSet E → MeasurableSet F →
    μ.real (X ⁻¹' E ∩ Y ⁻¹' {a} ∩ Z ⁻¹' F) * μ.real (Y ⁻¹' {a}) =
    μ.real (X ⁻¹' E ∩ Y ⁻¹' {a}) * μ.real (Y ⁻¹' {a} ∩ Z ⁻¹' F)

/-- Martingale test on every Borel event in the natural past for the
covering pairs of the diamond of times. -/
def DiamondMartingaleReal (μ : Measure Ω) (X Y B Z : Ω → ℝ) : Prop :=
  (∀ E : Set ℝ, MeasurableSet E → (∫ ω in X ⁻¹' E, Y ω-X ω ∂μ) = 0) ∧
  (∀ E : Set ℝ, MeasurableSet E → (∫ ω in X ⁻¹' E, B ω-X ω ∂μ) = 0) ∧
  (∀ E : Set (ℝ × ℝ), MeasurableSet E →
     (∫ ω in (fun ω => (X ω,Y ω)) ⁻¹' E, Z ω-Y ω ∂μ) = 0) ∧
  (∀ E : Set (ℝ × ℝ), MeasurableSet E →
     (∫ ω in (fun ω => (X ω,B ω)) ⁻¹' E, Z ω-B ω ∂μ) = 0)

def DiamondIncreasingReal (μ : Measure Ω) (X Y B Z : Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂μ, X ω ≤ Y ω ∧ X ω ≤ B ω ∧ Y ω ≤ Z ω ∧ B ω ≤ Z ω

theorem stochastic_no_markov_laws [IsProbabilityMeasure μ]
    (X Y B Z : Ω → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (hB : Measurable B) (hZ : Measurable Z)
    (lX : Measure.map X μ = S0) (lY : Measure.map Y μ = S1)
    (lB : Measure.map B μ = S2) (lZ : Measure.map Z μ = S3)
    (hi : DiamondIncreasingReal μ X Y B Z)
    (hK : MarkovChainReal μ X Y Z) : False := by
  rw [S0_eq] at lX; rw [S1_eq] at lY; rw [S2_eq] at lB; rw [S3_eq] at lZ
  let P := AtomPartition.ofLaw X hX so (fun _ => 1/2) (fun _ => by norm_num)
    so_inj (by norm_num [Fin.sum_univ_two]) lX
  let Q := AtomPartition.ofLaw Y hY sa (fun _ => 1) (fun _ => by norm_num)
    sa_inj (by norm_num [Fin.sum_univ_one]) lY
  let R := AtomPartition.ofLaw B hB sb (fun _ => 1/2) (fun _ => by norm_num)
    sb_inj (by norm_num [Fin.sum_univ_two]) lB
  let S := AtomPartition.ofLaw Z hZ sz (fun _ => 1/2) (fun _ => by norm_num)
    sz_inj (by norm_num [Fin.sum_univ_two]) lZ
  apply stochastic_no_actual_process P Q R S
  · intro i
    exact law_pointmass X hX so _ (fun _ => by norm_num) so_inj lX i
  · exact law_pointmass Y hY sa _ (fun _ => by norm_num) sa_inj lY 0
  · intro i
    exact law_pointmass B hB sb _ (fun _ => by norm_num) sb_inj lB i
  · intro i
    exact law_pointmass Z hZ sz _ (fun _ => by norm_num) sz_inj lZ i
  · exact hi
  · intro o a z
    exact hK {so o} {sz z} (sa a) (measurableSet_singleton _) (measurableSet_singleton _)

theorem martingale_no_markov_laws [IsProbabilityMeasure μ]
    (X Y B Z : Ω → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (hB : Measurable B) (hZ : Measurable Z)
    (lX : Measure.map X μ = M0) (lY : Measure.map Y μ = M1)
    (lB : Measure.map B μ = M2) (lZ : Measure.map Z μ = M3)
    (hM : DiamondMartingaleReal μ X Y B Z)
    (hK : MarkovChainReal μ X Y Z) : False := by
  rw [M0_eq] at lX; rw [M1_eq] at lY; rw [M2_eq] at lB; rw [M3_eq] at lZ
  let P := AtomPartition.ofLaw X hX mo po po_nonneg mo_inj po_sum lX
  let Q := AtomPartition.ofLaw Y hY ma pa pa_nonneg ma_inj pa_sum lY
  let R := AtomPartition.ofLaw B hB mb pb pb_nonneg mb_inj pb_sum lB
  let S := AtomPartition.ofLaw Z hZ mz pz pz_nonneg mz_inj pz_sum lZ
  apply martingale_no_actual_process P Q R S
  · intro i; exact law_pointmass X hX mo po po_nonneg mo_inj lX i
  · intro i; exact law_pointmass Y hY ma pa pa_nonneg ma_inj lY i
  · intro i; exact law_pointmass B hB mb pb pb_nonneg mb_inj lB i
  · intro i; exact law_pointmass Z hZ mz pz pz_nonneg mz_inj lZ i
  · exact hM
  · intro o a z
    exact hK {mo o} {mz z} (ma a) (measurableSet_singleton _) (measurableSet_singleton _)

/-- The origin-to-terminal martingale equality also follows on every
natural origin event by testing the A→Z identity on a cylindrical event
in the two-coordinate history. -/
theorem naturalMartingale_origin_terminal [IsFiniteMeasure μ]
    {O A B Z : Type} [Fintype O] [Fintype A] [Fintype B] [Fintype Z]
    {vo : O → ℝ} {va : A → ℝ} {vb : B → ℝ} {vz : Z → ℝ}
    (P : AtomPartition O μ vo) (Q : AtomPartition A μ va)
    (R : AtomPartition B μ vb) (S : AtomPartition Z μ vz)
    (h : NaturalMartingale P Q R S) :
    ∀ E : Set ℝ, MeasurableSet E → (∫ ω in P.X ⁻¹' E, S.X ω-P.X ω ∂μ) = 0 := by
  intro E hE
  have h1 := h.1 E hE
  have h2 := h.2.2.1 (E ×ˢ (univ : Set ℝ)) (hE.prod MeasurableSet.univ)
  have he : (fun ω => (P.X ω,Q.X ω)) ⁻¹' (E ×ˢ (univ : Set ℝ)) = P.X ⁻¹' E := by
    ext ω; simp
  rw [he] at h2
  calc
    _ = ∫ ω in P.X ⁻¹' E, ((S.X ω-Q.X ω)+(Q.X ω-P.X ω)) ∂μ := by
      apply integral_congr_ae
      filter_upwards with ω
      ring
    _ = (∫ ω in P.X ⁻¹' E, S.X ω-Q.X ω ∂μ) +
        (∫ ω in P.X ⁻¹' E, Q.X ω-P.X ω ∂μ) := integral_add
      (S.integrable_X.sub Q.integrable_X).restrict (Q.integrable_X.sub P.integrable_X).restrict
    _ = 0 := by rw [h1,h2,add_zero]

/-- Any square realization would induce precisely these four corner
laws. The negative conclusion already follows from the one corner
chain Markov condition. -/
theorem stochastic_square_no_markov [IsProbabilityMeasure μ] (X : ℝ → ℝ → Ω → ℝ)
    (hX : ∀ s t, UnitInterval s → UnitInterval t → Measurable (X s t))
    (hL : ∀ s t, UnitInterval s → UnitInterval t →
       Measure.map (X s t) μ = TwoLaw (lower s t) (upper s t))
    (hi : DiamondIncreasingReal μ (X 0 0) (X 1 0) (X 0 1) (X 1 1))
    (hK : MarkovChainReal μ (X 0 0) (X 1 0) (X 1 1)) : False := by
  have h0 : UnitInterval 0 := by constructor <;> norm_num
  have h1 : UnitInterval 1 := by constructor <;> norm_num
  exact stochastic_no_markov_laws _ _ _ _
    (hX 0 0 h0 h0) (hX 1 0 h1 h0) (hX 0 1 h0 h1) (hX 1 1 h1 h1)
    ((hL 0 0 h0 h0).trans S_corners.1)
    ((hL 1 0 h1 h0).trans S_corners.2.1)
    ((hL 0 1 h0 h1).trans S_corners.2.2.1)
    ((hL 1 1 h1 h1).trans S_corners.2.2.2) hi hK

theorem dc_square_no_markov [IsProbabilityMeasure μ] (X : ℝ → ℝ → Ω → ℝ)
    (hX : ∀ s t, UnitInterval s → UnitInterval t → Measurable (X s t))
    (hL : ∀ s t, UnitInterval s → UnitInterval t → Measure.map (X s t) μ = DCSquare s t)
    (hM : DiamondMartingaleReal μ (X 0 0) (X 1 0) (X 0 1) (X 1 1))
    (hK : MarkovChainReal μ (X 0 0) (X 1 0) (X 1 1)) : False := by
  have h0 : UnitInterval 0 := by constructor <;> norm_num
  have h1 : UnitInterval 1 := by constructor <;> norm_num
  exact martingale_no_markov_laws _ _ _ _
    (hX 0 0 h0 h0) (hX 1 0 h1 h0) (hX 0 1 h0 h1) (hX 1 1 h1 h1)
    ((hL 0 0 h0 h0).trans M_corners.1)
    ((hL 1 0 h1 h0).trans M_corners.2.1)
    ((hL 0 1 h0 h1).trans M_corners.2.2.1)
    ((hL 1 1 h1 h1).trans M_corners.2.2.2) hM hK

#print axioms stochastic_no_markov_laws
#print axioms martingale_no_markov_laws
#print axioms naturalMartingale_origin_terminal
#print axioms stochastic_square_no_markov
#print axioms dc_square_no_markov
end
end JuilletDiamond

