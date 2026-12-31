import Trajectory
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
namespace Branching
universe u
variable {Ω:Type u} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {A:Offspring}

/-- The literal sum of indicator variables of the actual maximal
deviation events; extended nonnegative value permits infinity. -/
def totalCount (A:Offspring) (ε:ℝ) (X:ℕ→ℕ→Ω→ℕ) (z:ℕ) (ω:Ω):E:=
  ∑' i:ℕ,(markNat A ε X 0 z i ω:E)

lemma totalCount_iSup (A:Offspring) (ε:ℝ) (X:ℕ→ℕ→Ω→ℕ) (z:ℕ) (ω:Ω):
    totalCount A ε X z ω=⨆ T:ℕ,(countMarks A ε X 0 z T ω:E):=by
  unfold totalCount
  rw [ENNReal.tsum_eq_iSup_nat]
  simp [countMarks,Nat.cast_sum]

/-- The extended positive exponential on integer counts: at an integer
N it is e^(θN), at infinity it is infinity (θ>0). Defining it as a
supremum avoids undefined arithmetic involving toReal of infinity. -/
def expOnCount (θ:ℝ) (N:E):E:=
  ⨆ i:ℕ, if (i:E)≤N then ENNReal.ofReal (Real.exp (θ*(i:ℝ))) else 0

lemma expOnCount_nat {θ:ℝ} (hθ:0≤θ) (n:ℕ):
    expOnCount θ (n:E)=ENNReal.ofReal (Real.exp (θ*(n:ℝ))):=by
  unfold expOnCount
  classical
  apply le_antisymm
  · apply iSup_le; intro i
    by_cases h:(i:E)≤(n:E)
    · rw [if_pos h]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hθ))
    · simp [h]
  · exact le_iSup_of_le n (by simp)

/-- Every finite integer below the supremum of a sequence of integer
counts is reached or overtaken by some finite count. -/
lemma nat_reach (c:ℕ→ℕ) (n:ℕ) (hn:(n:E)≤⨆ T:ℕ,(c T:E)):
    ∃ T:ℕ,n≤c T:=by
  by_cases hn0:n=0
  · exact ⟨0,by simp [hn0]⟩
  by_contra! h
  have hsup:(⨆ T:ℕ,(c T:E))≤(n-1:ℕ):=by
    apply iSup_le; intro T
    exact_mod_cast (show c T≤n-1 by have :=h T; omega)
  have hh:=hn.trans hsup
  have hnat:n≤n-1:=by exact_mod_cast hh
  omega

/-- The extended exponential of the supremum of integer counts equals
the supremum of the ordinary finite exponentials. -/
lemma expOnCount_iSup {θ:ℝ} (hθ:0≤θ) (c:ℕ→ℕ):
    expOnCount θ (⨆ T:ℕ,(c T:E))=⨆ T:ℕ,ENNReal.ofReal (Real.exp (θ*(c T:ℝ))):=by
  classical
  unfold expOnCount
  apply le_antisymm
  · apply iSup_le
    intro i
    by_cases hi:(i:E)≤⨆ T:ℕ,(c T:E)
    · rw [if_pos hi]
      obtain ⟨T,hT⟩:=nat_reach c i hi
      exact le_iSup_of_le T (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hT) hθ)))
    · simp [hi]
  · apply iSup_le
    intro T
    refine le_iSup_of_le (c T) ?_
    rw [if_pos (le_iSup (fun T=> (c T:E)) T)]

lemma log_pos_weight {t:E} (ht:0<t) (htt:t≠⊤):0<Real.log (1+t.toReal):=
  Real.log_pos (by linarith [ENNReal.toReal_pos (ne_of_gt ht) htt])

lemma exp_weight_nat {t:E} (htt:t≠⊤) (n:ℕ):
    ENNReal.ofReal (Real.exp (Real.log (1+t.toReal)*(n:ℝ)))=(1+t)^n:=by
  rw [mul_comm,Real.exp_nat_mul,Real.exp_log (by positivity),
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_add (by norm_num) ENNReal.toReal_nonneg,
    ENNReal.ofReal_one,ENNReal.ofReal_toReal htt]

/-- The actual finite path product has already been evaluated by the
iid row law. Pass to its increasing limit to get a positive
exponential moment for the actual infinite maximal-deviation count. -/
theorem infinite_exponential (I:IIDArray A Ω μ) (ε:ℝ) {t:E} (ht:0<t) (htt:t≠⊤)
    (hbound:∀ T z,expIter (stepKernel A) (markKernel A ε) t T z≤2):
    ∀ z:ℕ,(∫⁻ ω,expOnCount (Real.log (1+t.toReal)) (totalCount A ε I.X z ω) ∂μ)≤2:=by
  intro z
  let θ:=Real.log (1+t.toReal)
  have hθ:0<θ:=log_pos_weight ht htt
  have he:(fun ω=>expOnCount θ (totalCount A ε I.X z ω))=
      (fun ω=>⨆ T:ℕ,pathProduct I.X (expFactor A ε t) T 0 z ω):=by
    funext ω
    rw [totalCount_iSup,expOnCount_iSup hθ.le]
    apply iSup_congr
    intro T
    rw [show θ=Real.log (1+t.toReal) from rfl,exp_weight_nat htt,path_eq_count]
  change (∫⁻ ω,expOnCount θ (totalCount A ε I.X z ω) ∂μ)≤2
  rw [he,lintegral_iSup (fun T=>path_ambient_measurable I.X I.measurable_X (expFactor A ε t) T 0 z)]
  · apply iSup_le
    intro T
    rw [path_exp_integral I]
    exact hbound T z
  · intro T S hTS ω
    change pathProduct I.X (expFactor A ε t) T 0 z ω≤pathProduct I.X (expFactor A ε t) S 0 z ω
    rw [path_eq_count,path_eq_count]
    exact pow_le_pow_right₀ (show (1:E)≤1+t from le_self_add) (count_mono A ε I.X 0 z ω hTS)

lemma bernoulli_count (t:E) (n:ℕ):1+(n:E)*t≤(1+t)^n:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ]
    calc
      _=(1+(n:E)*t)+t:=by ring
      _≤(1+(n:E)*t)*(1+t):=by
        rw [mul_add,mul_one,add_mul,one_mul,←add_assoc]
        exact le_self_add
      _≤_:=mul_le_mul' ih le_rfl

lemma finite_count_integral (I:IIDArray A Ω μ) (ε:ℝ) (z T:ℕ):
    (∫⁻ ω,(countMarks A ε I.X 0 z T ω:E) ∂μ)=
      ∑ i∈Finset.range T,μ {ω|markedAt A ε I.X 0 z i ω}:=by
  unfold countMarks
  simp only [Nat.cast_sum]
  rw [lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    have he:(fun ω=>(markNat A ε I.X 0 z i ω:E))=
      ({ω|markedAt A ε I.X 0 z i ω}:Set Ω).indicator 1:=by
      funext ω
      classical
      by_cases h:markedAt A ε I.X 0 z i ω <;> simp [markNat,h]
    rw [he,lintegral_indicator_one (markedAt_measurable A ε I.X I.measurable_X 0 z i)]
  · intro i hi
    exact (measurable_of_countable (fun k:ℕ=>(k:E))).comp
      (markNat_measurable A ε I.X I.measurable_X 0 z i)

lemma finite_count_bound (I:IIDArray A Ω μ) (ε:ℝ) {t:E} (ht:0<t) (htt:t≠⊤)
    (hbound:∀ T z,expIter (stepKernel A) (markKernel A ε) t T z≤2) (z T:ℕ):
    (∫⁻ ω,(countMarks A ε I.X 0 z T ω:E) ∂μ)≤2/t:=by
  have hm:Measurable (fun ω=>(countMarks A ε I.X 0 z T ω:E)):=
    (measurable_of_countable (fun k:ℕ=>(k:E))).comp
      (count_measurable A ε I.X I.measurable_X 0 z T)
  apply (ENNReal.le_div_iff_mul_le (Or.inl ht.ne') (Or.inl htt)).mpr
  rw [mul_comm,←lintegral_const_mul t hm]
  calc
    _≤∫⁻ ω,pathProduct I.X (expFactor A ε t) T 0 z ω ∂μ:=by
      apply lintegral_mono
      intro ω
      change t*(countMarks A ε I.X 0 z T ω:E)≤pathProduct I.X (expFactor A ε t) T 0 z ω
      rw [path_eq_count,mul_comm]
      calc
        _≤1+(countMarks A ε I.X 0 z T ω:E)*t:=by exact le_add_self
        _≤_:=bernoulli_count t _
    _≤2:=by rw [path_exp_integral I]; exact hbound T z

/-- Unconditional complete convergence of the actual row-maximal events,
uniform in initial population. -/
theorem actual_complete (I:IIDArray A Ω μ) (ε:ℝ) {t:E} (ht:0<t) (htt:t≠⊤)
    (hbound:∀ T z,expIter (stepKernel A) (markKernel A ε) t T z≤2):
    ∀ z:ℕ,(∑' i:ℕ,μ {ω|markedAt A ε I.X 0 z i ω})≤2/t:=by
  intro z
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro T
  rw [←finite_count_integral I ε z T]
  exact finite_count_bound I ε ht htt hbound z T

/-- Uniform positive nonextinction probability at every finite horizon,
derived from the same checked growth path bound rather than assuming
the classical Galton-Watson extinction theorem. -/
theorem actual_survival_lower (I:IIDArray A Ω μ) {r:ℝ} (hr:1<r) {δ:E}
    (hδ:∀ k,0<k→∀ T,δ≤grow (stepKernel A) r T k):
    ∀ z:ℕ,0<z→∀ T:ℕ,δ≤μ {ω|0<state I.X 0 z T ω}:=by
  intro z hz T
  have hm:MeasurableSet {ω|0<state I.X 0 z T ω}:=
    (state_measurable I.X I.measurable_X T 0 z) (Set.to_countable _).measurableSet
  have he:(fun ω=>ind (fun ω=>0<state I.X 0 z T ω) ω)=
      ({ω|0<state I.X 0 z T ω}:Set Ω).indicator 1:=by
    funext ω
    classical
    by_cases h:0<state I.X 0 z T ω <;> simp [ind,h]
  calc
    δ≤grow (stepKernel A) r T z:=hδ z hz T
    _=∫⁻ ω,pathProduct I.X (growthFactor r) T 0 z ω ∂μ:=(path_growth_integral I r T 0 z).symm
    _≤∫⁻ ω,ind (fun ω=>0<state I.X 0 z T ω) ω ∂μ:=
      lintegral_mono (growth_path_positive I.X hr T 0 z hz)
    _=_:=by rw [he,lintegral_indicator_one hm]

#print axioms infinite_exponential
#print axioms actual_complete
#print axioms actual_survival_lower
end Branching
