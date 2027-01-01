import Calculus
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Prod

namespace MFC
open scoped BigOperators ENNReal Matrix
open MeasureTheory Set Matrix
noncomputable section

/-- Law of a random m-tuple of actual Borel measures. -/
abbrev Configuration (m:ℕ) := Fin m→Measure ℝ
abbrev Process (m:ℕ) := Measure (Configuration m)

/-- A counting measure, possibly with multiplicities. -/
def Counting {α:Type*} [MeasurableSpace α] (η:Measure α) : Prop :=
  ∃ x:ℕ→Option α, η=Measure.sum (fun n=>match x n with
    | none=>0
    | some y=>Measure.dirac y)

def PointLaw {m:ℕ} (P:Process m) : Prop :=
  IsProbabilityMeasure P ∧ ∀ᵐ N ∂P, ∀ j,
    Counting (N j) ∧ ∀ R:ℕ,N j (Icc (-(R:ℝ)) R)≠∞

def FiniteIntensity {m:ℕ} (P:Process m) : Prop :=
  ∀ j : Fin m,∀ R:ℕ,(∫⁻ N, N j (Icc (-(R:ℝ)) R) ∂P)≠∞

def SimpleLaw {m:ℕ} (P:Process m) : Prop :=
  ∀ᵐ N ∂P, ∀ x:ℝ, (∑ j,N j {x})≤1

def InfiniteDiv {m:ℕ} (P:Process m) : Prop :=
  ∀ n:ℕ,0<n → ∃ Q:Process m,PointLaw Q ∧
    P=Measure.map (fun N:Fin n→Configuration m=>fun j=>∑ i,N i j)
      (Measure.pi (fun _ : Fin n=>Q))

/-- The actual joint law, including possible infinite counts on unbounded sets. -/
def evalCounts {m q:ℕ} (A:Fin q→Set ℝ) (N:Configuration m) : Fin m→Fin q→ℝ≥0∞ :=
  fun j r=>N j (A r)

def jointLaw {m q:ℕ} (P:Process m) (A:Fin q→Set ℝ) :
    Measure (Fin m→Fin q→ℝ≥0∞) := Measure.map (evalCounts A) P

def EqualOrder {m:ℕ} (q:ℕ) (P Q:Process m) : Prop :=
  ∀ A:Fin q→Set ℝ,(∀ r,MeasurableSet (A r)) → jointLaw P A=jointLaw Q A

def Stationary {m:ℕ} (q:ℕ) (P:Process m) : Prop :=
  ∀ A:Fin q→Set ℝ,(∀ r,MeasurableSet (A r)) → ∀ t:ℝ,
    jointLaw P A=jointLaw P (shifted A t)

def StrictStationary {m:ℕ} (P:Process m) : Prop := ∀ q:ℕ,Stationary q P

/-- PGF on the bounded count distribution, exponent is the actual finite integer
    via its real value. On a bounded-set test PointLaw ensures finite counts a.s. -/
def pgf {m q:ℕ} (P:Process m) (A:Fin q→Set ℝ) (z:Fin m→Fin q→ℝ) : ℝ :=
  ∫ u, ∏ j,∏ r,z j r ^ (u j r).toReal ∂(jointLaw P A)

/-- A Poisson mass. -/
def poissonMass (rate:ℝ) (n:ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-rate)*rate^n/n.factorial)

/-- The disjoint-set joint distribution of the indicated coordinate is
    independent Poisson with the given mean measure. -/
def MarginalPoisson {m:ℕ} (P:Process m) (j:Fin m) (μ:Measure ℝ) : Prop :=
  ∀ q:ℕ,∀ A:Fin q→Set ℝ,(∀ r,MeasurableSet (A r))→BoundedSets A→
    Pairwise (fun i j=>Disjoint (A i) (A j)) →
    ∀ n:Fin q→ℕ,
    P {N|∀ r,N j (A r)=(n r:ℝ≥0∞)}=∏ r,poissonMass (μ.real (A r)) (n r)

def HomogeneousMarginals {m:ℕ} (P:Process m) : Prop :=
  ∀ j:Fin m,∃ c:ℝ≥0∞,c≠0 ∧ c≠∞ ∧ MarginalPoisson P j (c • volume)

/-- Generic tuple Poisson law: proper random counting measure and exact
    independent finite disjoint-set Poisson counts. -/
def TuplePoisson {k:ℕ} (μ:Measure (Fin k→ℝ))
    (L:Measure (Measure (Fin k→ℝ))) : Prop :=
  IsProbabilityMeasure L ∧ (∀ᵐ N ∂L, Counting N) ∧
    ∀ q:ℕ,∀ A:Fin q→Set (Fin k→ℝ),(∀ r,MeasurableSet (A r))→
      (∀ r,μ (A r)≠∞)→Pairwise (fun i j=>Disjoint (A i) (A j))→
      ∀ n:Fin q→ℕ,
      L {N|∀ r,N (A r)=(n r:ℝ≥0∞)}=∏ r,poissonMass (μ.real (A r)) (n r)

/-- Actual weighted pushforward of a tuple counting measure. -/
def cluster {k m:ℕ} (mark:Fin k→Fin m) (w:Fin k→ℕ)
    (η:Measure (Fin k→ℝ)) : Configuration m :=
  fun j=> ∑ i ∈ Finset.univ.filter (fun i=>mark i=j),
    (w i:ℝ≥0∞) • Measure.map (fun x=>x i) η

lemma evalCounts_meas {m q:ℕ} (A:Fin q→Set ℝ) (hA:∀r,MeasurableSet (A r)) :
    Measurable (@evalCounts m q A) := by
  apply measurable_pi_lambda
  intro j
  apply measurable_pi_lambda
  intro r
  exact (Measure.measurable_coe (hA r)).comp (measurable_pi_apply j)

lemma cluster_meas {k m:ℕ} (mark:Fin k→Fin m) (w:Fin k→ℕ) :
    Measurable (cluster mark w) := by
  apply measurable_pi_lambda
  intro j
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have HE : ∀ i:Fin k,Measurable (fun x:Fin k→ℝ=>x i) := fun i=>measurable_pi_apply i
  simp_rw [cluster,Measure.finsetSum_apply _ _ s,Measure.smul_apply,Measure.map_apply (HE _) hs,smul_eq_mul]
  apply Finset.measurable_fun_sum
  intro i _
  exact measurable_const.mul (Measure.measurable_coe ((HE i) hs))

/-- Generic marked simple process avoidance probability. -/
def voidLaw {m:ℕ} (P:Process m) (A:Fin m→Set ℝ) : ℝ≥0∞ :=
  P {N|∀ j,N j (A j)=0}

lemma eqOrder_stationary {m p:ℕ} {P Q:Process m} (H:EqualOrder p P Q)
    (HQ:Stationary p Q) : Stationary p P := by
  intro A hA t
  rw [H A hA,H (shifted A t) (shifted_meas A hA t)]
  exact HQ A hA t

lemma one_event_of_order {m p:ℕ} {P Q:Process m} (hp:0<p)
    (H:EqualOrder p P Q) (j:Fin m) (A:Set ℝ) (hA:MeasurableSet A) (c:ℝ≥0∞) :
    P {N|N j A=c}=Q {N|N j A=c} := by
  let r0:Fin p:=⟨0,hp⟩
  let B:Fin p→Set ℝ:=fun _=>A
  let S : Set (Fin m→Fin p→ℝ≥0∞):={u|u j r0=c}
  have hS:MeasurableSet S:=measurableSet_eq_fun
    ((measurable_pi_apply r0).comp (measurable_pi_apply j)) measurable_const
  have E:=congrArg (fun μ:Measure (Fin m→Fin p→ℝ≥0∞)=>μ S) (H B (fun _=>hA))
  simp only [jointLaw,Measure.map_apply (evalCounts_meas B (fun _=>hA)) hS] at E
  exact E

end
end MFC

