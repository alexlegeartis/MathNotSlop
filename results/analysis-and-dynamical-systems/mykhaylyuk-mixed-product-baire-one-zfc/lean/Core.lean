import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Tactic.Linarith

open Set Filter Topology
open scoped BigOperators
namespace Mykh
noncomputable section
/-- The full real coordinate dual, not the bounded coordinate dual. -/
def B (ι : Type*) : (ι →₀ ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun i => LinearMap.proj i)
abbrev E (ι : Type*) := WeakBilin (B ι)
def raw {ι : Type*} : E ι → ι →₀ ℝ := id
def weak {ι : Type*} : (ι →₀ ℝ) → E ι := id
def val {ι : Type*} (a : E ι) (i : ι) : ℝ := raw a i
def support {ι : Type*} (a : E ι) : Finset ι := (raw a).support
def L {ι : Type*} (c : ι → ℝ) (a : E ι) : ℝ := B ι a c
lemma L_sum {ι : Type*} (c : ι → ℝ) (a : E ι) :
    L c a = ∑ i ∈ support a, val a i * c i := by
  classical
  change ((Finsupp.linearCombination ℝ (fun i : ι => LinearMap.proj i)) (raw a)) c = _
  rw [Finsupp.linearCombination_apply]
  unfold support val
  simp [Finsupp.sum,smul_eq_mul]
lemma L_cont {ι : Type*} (c : ι → ℝ) : Continuous (L c) :=
  WeakBilin.eval_continuous (B ι) c
lemma L_single {ι : Type*} (i : ι) (r : ℝ) (c : ι → ℝ) :
    L c (weak (Finsupp.single i r)) = r*c i := by
  classical
  change ((Finsupp.linearCombination ℝ (fun j : ι => LinearMap.proj j)) (Finsupp.single i r)) c = _
  rw [Finsupp.linearCombination_single]
  simp [smul_eq_mul]
lemma val_cont {ι : Type*} (i : ι) : Continuous (fun a : E ι => val a i) := by
  classical
  let c : ι → ℝ := fun j => if j=i then 1 else 0
  have H (a : E ι) : L c a = val a i := by
    rw [L_sum]
    simp only [c,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq']
    by_cases h : i ∈ support a
    · simp [h]
    · have h' : val a i = 0 := by
        simpa [val,support,Finsupp.mem_support_iff] using h
      simp [h,h']
  rw [show (fun a : E ι => val a i) = L c from funext (fun a => (H a).symm)]
  exact L_cont c
lemma val_ext {ι : Type*} {a b : E ι} (h : ∀ i, val a i = val b i) : a=b :=
  Finsupp.ext h
lemma B_inj (ι : Type*) : Function.Injective (B ι) := by
  intro a b h
  apply Finsupp.ext
  intro i
  classical
  let c : ι → ℝ := fun j => if j=i then 1 else 0
  have H (a : ι →₀ ℝ) : L c (weak a) = a i := by
    rw [L_sum]
    simp only [c,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq']
    change (if i ∈ a.support then a i else 0) = a i
    by_cases hi : i ∈ a.support
    · simp [hi]
    · have h' : a i=0 := by simpa [Finsupp.mem_support_iff] using hi
      simp [hi,h']
  rw [← H a,← H b]
  exact congrArg (fun l : (ι → ℝ) →ₗ[ℝ] ℝ => l c) h
instance (ι : Type*) : T2Space (E ι) :=
  (WeakBilin.isEmbedding (B_inj ι)).t2Space
instance (ι : Type*) : CompletelyRegularSpace (E ι) :=
  (WeakBilin.isEmbedding (B_inj ι)).isInducing.completelyRegularSpace

def BaireOne {α : Type*} [TopologicalSpace α] (f : α → ℝ) : Prop :=
  ∃ g : ℕ → α → ℝ, (∀ n, Continuous (g n)) ∧ ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))

lemma BaireOne.comp {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → ℝ} (hf : BaireOne f) {g : β → α} (hg : Continuous g) :
    BaireOne (f ∘ g) := by
  obtain ⟨F,hF,h⟩ := hf
  exact ⟨fun n => F n ∘ g,fun n => (hF n).comp hg,fun x => h (g x)⟩

def ann {ι : Type*} (A : Finset ι) (R : ℕ) : Set (E ι) :=
  {a | support a = A ∧ ∀ i ∈ A, (1:ℝ)/(R:ℝ) ≤ |val a i| ∧ |val a i| ≤ (R:ℝ)}

lemma covered {ι : Type*} (a : E ι) : ∃ R : ℕ, 1 ≤ R ∧ a ∈ ann (support a) R := by
  classical
  let A := support a
  let M := ∑ i ∈ A, (|val a i|+1/|val a i|)
  obtain ⟨R,hR⟩ := exists_nat_gt (M+1)
  have hn : ∀ i ∈ A, 0 < |val a i| := by
    intro i hi
    exact abs_pos.mpr (Finsupp.mem_support_iff.mp hi)
  have hm : 0 ≤ M := Finset.sum_nonneg fun i hi => by positivity
  have hRp : 0 < (R:ℝ) := by linarith
  have hRn : 0 < R := by exact_mod_cast hRp
  refine ⟨R,by omega,rfl,fun i hi => ?_⟩
  have hB := Finset.single_le_sum (f:=fun i => |val a i|+1/|val a i|)
    (fun j hj => by positivity) hi
  have hB' : |val a i|+1/|val a i| ≤ M := hB
  have h1 : 0 < (1:ℝ)/|val a i| := one_div_pos.mpr (hn i hi)
  refine ⟨?_,by linarith⟩
  have hh : (1:ℝ)/|val a i| ≤ R := by linarith [abs_nonneg (val a i)]
  exact (div_le_iff₀ hRp).2 (by
    have H := (div_le_iff₀ (hn i hi)).mp hh
    simpa [mul_comm] using H)
end
end Mykh
