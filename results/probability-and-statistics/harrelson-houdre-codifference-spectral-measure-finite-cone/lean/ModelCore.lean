import Process
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Order.IntermediateValue
open scoped BigOperators ComplexConjugate
open MeasureTheory Set
namespace Codiff
noncomputable section

/-- Two continuous logarithms agreeing at zero of the same
characteristic function agree everywhere along the line. -/
theorem curve_log_unique {f g : ℝ→ℂ} (hf : Continuous f) (hg : Continuous g)
    (h0 : f 0=g 0) (h : ∀ r, Complex.exp (f r)=Complex.exp (g r)) : f=g := by
  let a := fun r => ((f r-g r).im)/(2*Real.pi)
  have ha : Continuous a := (Complex.continuous_im.comp (hf.sub hg)).div_const _
  have hzero : a 0=0 := by simp [a,h0]
  have hi (r : ℝ) : ∃ n : ℤ, a r=(n:ℝ) := by
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (h r)
    refine ⟨n,?_⟩
    unfold a
    rw [hn,add_sub_cancel_left]
    simp [Complex.mul_im,Complex.mul_re]
  have haz (r : ℝ) : a r=0 := by
    obtain ⟨n,hn⟩ := hi r
    by_contra hnz
    have n0 : n≠0 := by intro H; apply hnz; simp [hn,H]
    by_cases np : 0<n
    · have h1 : (1:ℝ)≤a r := by rw [hn]; exact_mod_cast (show (1:ℤ)≤n by omega)
      obtain ⟨s,hs⟩ := intermediate_value_univ (0:ℝ) r ha
        (show (1/2:ℝ)∈Icc (a 0) (a r) from ⟨by linarith,by linarith⟩)
      obtain ⟨k,hk⟩ := hi s
      have H : (0:ℤ)<k := by exact_mod_cast (show (0:ℝ)<(k:ℝ) by linarith)
      have H' : (k:ℝ)≥(1:ℝ) := by exact_mod_cast (show (1:ℤ)≤k by omega)
      linarith
    · have h1 : a r≤(-1:ℝ) := by rw [hn]; exact_mod_cast (show n≤(-1:ℤ) by omega)
      obtain ⟨s,hs⟩ := intermediate_value_univ r (0:ℝ) ha
        (show (-1/2:ℝ)∈Icc (a r) (a 0) from ⟨by linarith,by linarith⟩)
      obtain ⟨k,hk⟩ := hi s
      have H : k<0 := by exact_mod_cast (show (k:ℝ)<(0:ℝ) by linarith)
      have H' : (k:ℝ)≤(-1:ℝ) := by exact_mod_cast (show k≤(-1:ℤ) by omega)
      linarith
  funext r
  apply Complex.ext
  · exact Complex.re_eq_re_of_cexp_eq_cexp (h r)
  · have H := haz r
    unfold a at H
    exact sub_eq_zero.mp (by simpa [Complex.sub_im,Real.pi_ne_zero] using H)

def testMap {I : Type*} {d : ℕ} (j : Fin d→I) (a : Fin d→ℝ) : I→₀ℝ :=
  ∑ i,Finsupp.single (j i) (a i)

theorem testMap_zero {I : Type*} {d : ℕ} (j : Fin d→I) : testMap j 0=0 := by simp [testMap]
theorem testMap_smul {I : Type*} {d : ℕ} (j : Fin d→I) (r : ℝ) (a : Fin d→ℝ) :
    testMap j (r • a)=r • testMap j a := by
  unfold testMap
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Pi.smul_apply,Finsupp.smul_single]

theorem testMap_surj {I : Type*} (t : I→₀ℝ) :
    ∃ (d : ℕ) (j : Fin d→I) (a : Fin d→ℝ), testMap j a=t := by
  classical
  let e := t.support.equivFin.symm
  let j : Fin t.support.card→I := fun k => (e k).val
  let a : Fin t.support.card→ℝ := fun k => t (j k)
  refine ⟨_,j,a,?_⟩
  unfold testMap
  calc
    _ = ∑ x : t.support, Finsupp.single x.val (t x.val) :=
      Fintype.sum_equiv e _ _ fun k => rfl
    _ = ∑ x ∈ t.support, Finsupp.single x (t x) := by
      simpa using (Finset.sum_attach t.support (fun x => Finsupp.single x (t x)))
    _ = t := Finsupp.sum_single t

def testHom {I : Type*} (x : I→ℝ) : (I→₀ℝ) →+ ℝ where
  toFun t := linearTest t x
  map_zero' := by simp [linearTest]
  map_add' t u := by
    unfold linearTest
    exact Finsupp.sum_add_index' (fun i => zero_mul (x i)) fun i a b => add_mul a b (x i)

theorem linearTest_single {I : Type*} (i : I) (a : ℝ) (x : I→ℝ) :
    linearTest (Finsupp.single i a) x = a*x i := by
  unfold linearTest
  exact Finsupp.sum_single_index (zero_mul _)

theorem linearTest_sum {I : Type*} {d : ℕ} (j : Fin d→I) (a : Fin d→ℝ) (x : I→ℝ) :
    linearTest (testMap j a) x = ∑ i,a i*x (j i) := by
  change testHom x (∑ i,Finsupp.single (j i) (a i))=_
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => linearTest_single (j i) (a i) x

theorem char_project {I : Type*} (P : Measure (I→ℝ)) {d : ℕ} (j : Fin d→I)
    (a : Fin d→ℝ) :
    finiteChar (Measure.map (fun x : I→ℝ => fun i => x (j i)) P) a =
      characteristic P (testMap j a) := by
  unfold finiteChar characteristic
  have hproj : Measurable (fun x : I→ℝ => fun i : Fin d => x (j i)) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (j i)
  have hf : Continuous (fun y : Fin d→ℝ =>
      Complex.exp (((∑ i,a i*y i:ℝ):ℂ)*Complex.I)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))).mul continuous_const)
  rw [integral_map hproj.aemeasurable hf.measurable.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with x
  simp [linearTest_sum]

/-- Ordinary finite-marginal infinite divisibility in characteristic-function
language: only power roots of probability laws are required, not a given log. -/
def RawID {I : Type*} (P : Measure (I→ℝ)) : Prop :=
  IsProbabilityMeasure P ∧ ∀ (d : ℕ) (j : Fin d→I) (N : ℕ), 0<N →
    ∃ Q : Measure (Fin d→ℝ), IsProbabilityMeasure Q ∧
      ∀ a : Fin d→ℝ, (finiteChar Q a)^N=characteristic P (testMap j a)

theorem raw_of_normalized {I : Type*} (P : IDLaw I) : RawID P.law := by
  refine ⟨P.prob,?_⟩
  intro d j N hN
  obtain ⟨Q,hQ,hq⟩ := P.roots d j N hN
  refine ⟨Q,hQ,?_⟩
  intro a
  rw [hq,←Complex.exp_nat_mul,←P.char_eq]
  congr 1
  change (N:ℂ)*(P.psi (testMap j a)/(N:ℂ))=P.psi (testMap j a)
  field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne']

/-- Classical finite-dimensional normalized logarithm and ID roots,
strictly before any stationarity or moving-average condition.
Sato, Stochastic integrals... (2014), p.2, paragraph before Th1.2
and Th1.2 itself (scaling every triplet by 1/N). -/
def FiniteLogPrior : Prop :=
  ∀ (d : ℕ) (P : Measure (Fin d→ℝ)), IsProbabilityMeasure P →
    (∀ N : ℕ, 0<N → ∃ Q : Measure (Fin d→ℝ), IsProbabilityMeasure Q ∧
      ∀ a : Fin d→ℝ,(finiteChar Q a)^N=finiteChar P a) →
    ∃ L : (Fin d→ℝ)→ℂ, L 0=0 ∧ Continuous L ∧
      (∀ a, Complex.exp (L a)=finiteChar P a) ∧
      (∀ N : ℕ, 0<N → ∃ Q : Measure (Fin d→ℝ), IsProbabilityMeasure Q ∧
        ∀ a, finiteChar Q a=Complex.exp (L a/(N:ℂ)))

end
end Codiff
