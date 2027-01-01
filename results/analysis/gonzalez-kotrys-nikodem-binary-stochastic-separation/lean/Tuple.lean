import Process
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.EquivFin
open Finset Set Filter MeasureTheory Finsupp
noncomputable section
namespace StochSep
variable {E M Ω : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup M] [Module ℝ M] [MeasurableSpace Ω]

def tupleWeight {ι : Type*} [Fintype ι] (t : ι→E) (a : ι→ℝ) : Weight E :=
  ∑ i, Finsupp.single (t i) (a i)

theorem weight_mass {ι : Type*} [Fintype ι] (t : ι→E) (a : ι→ℝ) :
    mass (tupleWeight t a)=∑ i,a i := by
  simp [tupleWeight,mass,map_sum]
theorem weight_center {ι : Type*} [Fintype ι] (t : ι→E) (a : ι→ℝ) :
    center (tupleWeight t a)=∑ i,a i • t i := by
  simp [tupleWeight,center,map_sum]
theorem weight_avg {ι : Type*} [Fintype ι] (Y : E→M) (t : ι→E) (a : ι→ℝ) :
    avg Y (tupleWeight t a)=∑ i,a i • Y (t i) := by
  simp [tupleWeight,avg,map_sum]
theorem weight_avg_eval {ι : Type*} [Fintype ι] (Y : E→Ω→ℝ) (t : ι→E) (a : ι→ℝ) (ω : Ω) :
    avg Y (tupleWeight t a) ω=∑ i,a i*Y (t i) ω := by
  simp [weight_avg,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem weight_apply {ι : Type*} [Fintype ι] (t : ι→E) (a : ι→ℝ) (x : E) :
    tupleWeight t a x=∑ i, Finsupp.single (t i) (a i) x := by
  simp [tupleWeight,Finsupp.finsetSum_apply]
theorem weight_support {ι : Type*} [Fintype ι] [DecidableEq E] (t : ι→E) (a : ι→ℝ) :
    (tupleWeight t a).support⊆univ.image t := by
  intro x hx
  by_contra hn
  have H := Finsupp.mem_support_iff.1 hx
  rw [weight_apply] at H
  have hzero (i : ι) (_ : i∈(Finset.univ : Finset ι)) : Finsupp.single (t i) (a i) x=0 := by
    have H' : t i≠x := fun e=>hn (mem_image.mpr ⟨i,mem_univ _,e⟩)
    simp [Finsupp.single_apply,H']
  exact H (sum_eq_zero hzero)

theorem weight_card {ι : Type*} [Fintype ι] (t : ι→E) (a : ι→ℝ) :
    (tupleWeight t a).support.card≤Fintype.card ι := by
  classical
  exact (Finset.card_le_card (weight_support t a)).trans (card_image_le.trans_eq (card_univ))

theorem weight_valid {ι : Type*} [Fintype ι] {D : Set E} (t : ι→E) (a : ι→ℝ)
    (ht : ∀ i,t i∈D) (ha : ∀ i,0≤a i) (hs : ∑ i,a i=1) :
    Valid D (tupleWeight t a) := by
  classical
  refine ⟨?_,by rwa [weight_mass],?_⟩
  · intro x
    rw [weight_apply]
    apply sum_nonneg
    intro i hi
    simp [Finsupp.single_apply]
    split <;> simp [ha]
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp (weight_support t a hx)
    exact ht i

def TupleTest (μ : Measure Ω) (D : Set E) (k : ℕ) (X Y : E→Ω→ℝ) : Prop :=
  ∀ n : ℕ, n≤k → ∀ t : Fin n→E, ∀ a : Fin n→ℝ,
    (∀ i,t i∈D) → (∀ i,0≤a i) → (∑ i,a i=1) →
    ∀ᵐ ω ∂μ,X (∑ i,a i • t i) ω≤∑ i,a i*Y (t i) ω

theorem tupleTest_iff_test (μ : Measure Ω) (D : Set E) (k : ℕ) (X Y : E→Ω→ℝ) :
    TupleTest μ D k X Y ↔ Test μ D k X Y := by
  constructor
  · intro H f hf hk
    classical
    let e : Fin f.support.card ≃ ↥f.support := (Fintype.equivFinOfCardEq (by simp)).symm
    let t : Fin f.support.card→E := fun i=>(e i).val
    let a : Fin f.support.card→ℝ := fun i=>f (t i)
    have hsum1 : ∑ i,a i=1 := by
      unfold a t
      rw [e.sum_comp (fun j : ↥f.support=>f j.val),Finset.sum_coe_sort f.support (fun j:E=>f j),←mass_eq,hf.sum_one]
    have hc : (∑ i,a i • t i)=center f := by
      unfold a t
      rw [e.sum_comp (fun j : ↥f.support=>f j.val • j.val),Finset.sum_coe_sort f.support (fun j:E=>f j • j),←center_eq]
    have hY (ω : Ω) : (∑ i,a i*Y (t i) ω)=avg Y f ω := by
      unfold a t
      rw [e.sum_comp (fun j : ↥f.support=>f j.val*Y j.val ω),Finset.sum_coe_sort f.support (fun j:E=>f j*Y j ω),←avg_eval]
    have ht (i : Fin f.support.card) : t i∈D := hf.points (e i).val (e i).property
    have ha (i : Fin f.support.card) : 0≤a i := hf.nonneg (t i)
    filter_upwards [H f.support.card hk t a ht ha hsum1] with ω hh
    rwa [hc,hY] at hh
  · intro H n hn t a ht ha hsum
    have h := H (tupleWeight t a) (weight_valid t a ht ha hsum) ((weight_card t a).trans (by simpa using hn))
    filter_upwards [h] with ω hh
    rwa [weight_center,weight_avg_eval] at hh

def BinaryTest (μ : Measure Ω) (D : Set E) (X Y : E→Ω→ℝ) : Prop :=
  ∀ x∈D, ∀ y∈D, ∀ a : ℝ, 0≤a → a≤1 →
      ∀ᵐ ω ∂μ,X (a•x+(1-a)•y) ω≤a*Y x ω+(1-a)*Y y ω

theorem binary_to_tuple {μ : Measure Ω} {D : Set E} {X Y : E→Ω→ℝ}
    (H : BinaryTest μ D X Y) : TupleTest μ D 2 X Y := by
  intro n hn t a ht ha hsum
  interval_cases n
  · simp at hsum
  · have h1 : a 0=1 := by simpa using hsum
    have H' := H (t 0) (ht 0) (t 0) (ht 0) 1 (by norm_num) (by norm_num)
    simpa [h1] using H'
  · have h1 : a 0+a 1=1 := by simpa [Fin.sum_univ_two] using hsum
    have h2 : a 1=1-a 0 := by linarith
    have H' := H (t 0) (ht 0) (t 1) (ht 1) (a 0) (ha 0) (by linarith [ha 1])
    simpa [Fin.sum_univ_two,h2] using H'

theorem tuple_to_binary {μ : Measure Ω} {D : Set E} {X Y : E→Ω→ℝ}
    (H : TupleTest μ D 2 X Y) : BinaryTest μ D X Y := by
  intro x hx y hy a ha ha1
  let t : Fin 2→E := ![x,y]
  let w : Fin 2→ℝ := ![a,1-a]
  have hT (i : Fin 2) : t i∈D := by fin_cases i <;> simp [t,hx,hy]
  have hW (i : Fin 2) : 0≤w i := by fin_cases i <;> simp [w,ha,ha1]
  have hS : ∑ i,w i=1 := by simp [Fin.sum_univ_two,w]
  simpa [Fin.sum_univ_two,t,w] using H 2 (by decide) t w hT hW hS

end StochSep
