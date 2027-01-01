import Normalize
open scoped NNReal ENNReal BigOperators
open MeasureTheory Set Filter Topology Finset
namespace Carlson
noncomputable section

/-- Finite product weights on the actual dependent product measurable space. -/
def productWeights {n:ℕ} {Ω:Fin n→Type} [∀ i,MeasurableSpace (Ω i)]
    (w:∀ i,Weights (Ω i)) : Weights (∀ i,Ω i) where
  w := fun x=>∏ i,(w i).w (x i)
  w0 := fun x=>∏ i,(w i).w0 (x i)
  w1 := fun x=>∏ i,(w i).w1 (x i)
  mw := Finset.measurable_prod univ (fun i _=>(w i).mw.comp (measurable_pi_apply i))
  mw0 := Finset.measurable_prod univ (fun i _=>(w i).mw0.comp (measurable_pi_apply i))
  mw1 := Finset.measurable_prod univ (fun i _=>(w i).mw1.comp (measurable_pi_apply i))
  pos0 := fun x=>Finset.prod_pos (fun i _=> (w i).pos0 (x i))
  pos1 := fun x=>Finset.prod_pos (fun i _=> (w i).pos1 (x i))

def Region (p:Params) (k:ℕ) (s:Fin k→ℝ) : Prop :=
  (∀ i,s i≤p.dq) ∧ ((k:ℝ)-1)*p.dq≤∑ i,s i

def ProductHyp (p:Params) (k n:ℕ) (s:Fin k→ℝ) {Ω:Fin n→Type}
    [∀ i,MeasurableSpace (Ω i)] (μ:∀ i,Measure (Ω i)) (w:∀ i,Weights (Ω i)) : Prop :=
  (∀ i:Fin n, ∀ h : i.val < k, L (s ⟨i.val,h⟩) (μ i) (B p (w i))<∞ ∧
     ∃ M:ℝ≥0,∀ m:ℤ, μ i (shell (w i) m)≤(M:ℝ≥0∞)) ∧
  (∀ i:Fin n, k ≤ i.val → L p.dq (μ i) (B p (w i))<∞)

/-- Universal implication in the first k shell-controlled coordinates, with
any number of additional factors at the prescribed exponent q. -/
def Universal (p:Params) (k:ℕ) (s:Fin k→ℝ) : Prop :=
  ∀ n:ℕ, k ≤ n → ∀ (Ω:Fin n→Type) (m:∀ i,MeasurableSpace (Ω i)),
    letI := m
    ∀ (μ:∀ i,Measure (Ω i)), (∀ i,SigmaFinite (μ i)) → ∀ (w:∀ i,Weights (Ω i)),
      ProductHyp p k n s μ w → Holds p (Measure.pi μ) (productWeights w)

/-- The known sufficient criterion, Larsson (2003) Thm 5 pp.61–62, Eq. (17)–(18).
Only the stated sufficient implication is a prior; necessity is not an input. -/
def LarssonSufficiency : Prop := ∀ p:Params,∀ k:ℕ,∀ s:Fin k→ℝ,
  (∀ i,0≤s i) → Region p k s → Universal p k s

lemma all_special {p:Params} {k:ℕ} {s:Fin k→ℝ} {Ω:Fin k→Type}
    [∀ i,MeasurableSpace (Ω i)] {μ:∀ i,Measure (Ω i)} {w:∀ i,Weights (Ω i)}
    (h:∀ i, L (s i) (μ i) (B p (w i))<∞ ∧
      ∃ M:ℝ≥0,∀ m:ℤ,μ i (shell (w i) m)≤(M:ℝ≥0∞)) : ProductHyp p k k s μ w := by
  refine ⟨fun i hi=>?_,fun i hi=>(False.elim ((not_le_of_gt i.isLt) hi))⟩
  exact h i

/-- Generic weighted counting measure; all coordinate atomic measures below
are sigma finite and have finite point masses. -/
def atomic (m:ℤ→ℝ≥0) : Measure ℤ := Measure.sum (fun j=>(m j:ℝ≥0∞) • Measure.dirac j)

lemma atomic_singleton (m:ℤ→ℝ≥0) (j:ℤ) : atomic m {j}=(m j:ℝ≥0∞) := by
  rw [atomic,Measure.sum_apply _ (measurableSet_singleton j)]
  simp only [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ (measurableSet_singleton j),Set.indicator_apply,Set.mem_singleton_iff]
  rw [tsum_eq_single j] <;> simp_all
instance atomic_sigmaFinite (m:ℤ→ℝ≥0) : SigmaFinite (atomic m) := by
  rw [Measure.sigmaFinite_iff_measure_singleton_lt_top]
  intro j; rw [atomic_singleton]; exact ENNReal.coe_lt_top
/-- Later counterexamples can use the k active factors alone. -/
lemma universal_special {p:Params} {k:ℕ} {s:Fin k→ℝ} (u:Universal p k s)
    (μ:Fin k→Measure ℤ) [∀ i,SigmaFinite (μ i)] (w:Fin k→Weights ℤ)
    (h:∀ i,L (s i) (μ i) (B p (w i))<∞ ∧
      ∃ M:ℝ≥0,∀ m:ℤ,μ i (shell (w i) m)≤(M:ℝ≥0∞)) :
    Holds p (Measure.pi μ) (productWeights w) :=
  u k le_rfl (fun _=>ℤ) (fun _=>inferInstance) μ (fun _=>inferInstance) w (all_special h)

lemma atomic_integral (m:ℤ→ℝ≥0) (F:ℤ→ℝ≥0∞) :
    (∫⁻ j,F j ∂atomic m)=∑' j,(m j:ℝ≥0∞)*F j := by
  rw [atomic,lintegral_sum_measure]
  congr 1; funext j; rw [lintegral_smul_measure,lintegral_dirac]; rfl
lemma atomic_apply (m:ℤ→ℝ≥0) (E:Set ℤ) : atomic m E=∑' j, E.indicator (fun j=>(m j:ℝ≥0∞)) j := by
  classical
  rw [atomic,Measure.sum_apply _ E.to_countable.measurableSet]
  congr 1; funext j
  by_cases hj:j∈E <;> simp [Measure.smul_apply,Measure.dirac_apply' _ E.to_countable.measurableSet,hj]
lemma L_atomic {d:ℝ} (hd:0<d) (m f:ℤ→ℝ≥0) :
    L d (atomic m) f=(∑' j,(m j:ℝ≥0∞)*(f j:ℝ≥0∞)^(1/d))^d := by
  rw [L_integral hd,atomic_integral]

lemma product_atom_single {k:ℕ} (m:Fin k→ℤ→ℝ≥0) (x:Fin k→ℤ) :
    Measure.pi (fun i=>atomic (m i)) {x}=∏ i,(m i (x i):ℝ≥0∞) := by
  rw [Measure.pi_singleton]
  simp_rw [atomic_singleton]

lemma product_atom_finite {k:ℕ} (m:Fin k→ℤ→ℝ≥0) (F:Finset (Fin k→ℤ)) :
    Measure.pi (fun i=>atomic (m i)) (F:Set (Fin k→ℤ))=∑ x∈F,∏ i,(m i (x i):ℝ≥0∞) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert x F hx ih =>
    rw [Finset.coe_insert,Set.insert_eq, measure_union (by simp [Set.disjoint_singleton_left,hx]) F.measurableSet,ih,product_atom_single,Finset.sum_insert hx]

/-- Weights with values at every integer given explicitly. -/
def discreteWeights (w0 w1 b:ℤ→ℝ≥0) (h0:∀ j,0<w0 j) (h1:∀ j,0<w1 j) : Weights ℤ where
  w := b
  w0 := w0
  w1 := w1
  mw := measurable_of_countable _
  mw0 := measurable_of_countable _
  mw1 := measurable_of_countable _
  pos0 := h0
  pos1 := h1

end
end Carlson
