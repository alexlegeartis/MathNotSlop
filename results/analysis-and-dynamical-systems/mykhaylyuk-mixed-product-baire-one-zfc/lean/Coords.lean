import Core
import Mathlib.Data.Finsupp.Basic
open Set Filter Topology
open scoped BigOperators Classical
namespace Mykh
noncomputable section
variable {ι : Type*}
def embed (A : Finset ι) (x : A → ℝ) : E ι := by
  classical
  exact weak (Finsupp.onFinset A (fun i => if h : i∈A then x ⟨i,h⟩ else 0)
    (fun i hi => by by_contra hn; exact hi (by simp [hn])))
lemma val_embed (A : Finset ι) (x : A→ℝ) (i : ι) :
    val (embed A x) i = if h : i∈A then x ⟨i,h⟩ else 0 := by
  classical
  rfl
lemma support_embed (A : Finset ι) (x : A → ℝ) : support (embed A x) ⊆ A := by
  intro i hi
  by_contra h
  have H := val_embed A x i
  simp only [dif_neg h] at H
  exact (Finsupp.mem_support_iff.mp hi) H
lemma L_embed (A : Finset ι) (x : A→ℝ) (c : ι→ℝ) :
    L c (embed A x) = ∑ i ∈ A, (if h : i∈A then x ⟨i,h⟩ else 0)*c i := by
  classical
  rw [L_sum]
  simp_rw [val_embed]
  apply Finset.sum_subset (support_embed A x)
  intro i hi hn
  have H := Finsupp.notMem_support_iff.mp hn
  change val (embed A x) i = 0 at H
  rw [val_embed] at H
  exact mul_eq_zero_of_left H _

lemma embed_cont (A : Finset ι) : Continuous (embed A) := by
  classical
  apply WeakBilin.continuous_of_continuous_eval
  intro c
  change Continuous (fun x : A→ℝ => L c (embed A x))
  simp_rw [L_embed]
  apply continuous_finsetSum
  intro i hi
  simp only [dif_pos hi]
  exact (continuous_apply (⟨i,hi⟩ : A)).mul continuous_const

def coord (A : Finset ι) (a : E ι) : A→ℝ := fun i => val a i.val
lemma coord_cont (A : Finset ι) : Continuous (coord A) :=
  continuous_pi fun i => val_cont i.val
lemma coord_embed (A : Finset ι) (x : A→ℝ) : coord A (embed A x)=x := by
  classical
  ext i
  simp [coord,val_embed,i.property]
def trunc (A : Finset ι) (a : E ι) := embed A (coord A a)
lemma trunc_cont (A : Finset ι) : Continuous (trunc A) := (embed_cont A).comp (coord_cont A)
lemma val_trunc (A : Finset ι) (a : E ι) (i : ι) :
    val (trunc A a) i = if i∈A then val a i else 0 := by
  classical
  rw [trunc,val_embed]
  by_cases h : i∈A <;> simp [h,coord]
lemma support_trunc (A : Finset ι) (a : E ι) : support (trunc A a) = support a ∩ A := by
  classical
  ext i
  simp only [support,Finsupp.mem_support_iff,Finset.mem_inter]
  change (val (trunc A a) i ≠ 0) ↔ val a i ≠ 0 ∧ i∈A
  rw [val_trunc]
  change ((if i∈A then val a i else 0) ≠ 0) ↔ val a i ≠ 0 ∧ i∈A
  by_cases h : i∈A <;> simp [h]
lemma trunc_eq (A : Finset ι) (a : E ι) (h : support a ⊆ A) : trunc A a = a := by
  classical
  apply val_ext
  intro i
  rw [val_trunc]
  by_cases hi : i∈A
  · simp [hi]
  · have H : i∉support a := fun e => hi (h e)
    simp [hi,show val a i=0 from Finsupp.notMem_support_iff.mp H]
lemma trunc_trunc (A B : Finset ι) (a : E ι) (h : B⊆A) :
    trunc B (trunc A a) = trunc B a := by
  classical
  apply val_ext
  intro i
  rw [val_trunc,val_trunc,val_trunc]
  by_cases hi : i∈B
  · simp [hi,h hi]
  · simp [hi]
lemma trunc_empty (a : E ι) : trunc ∅ a = 0 := by
  apply val_ext
  intro i
  change val (trunc ∅ a) i = val (0 : E ι) i
  rw [val_trunc]
  simp only [Finset.notMem_empty,if_false]
  rfl
lemma embed_coord_eq (A : Finset ι) (a : E ι) (h : support a ⊆ A) :
    embed A (coord A a) = a := trunc_eq A a h

def localBaire (f : E ι→ℝ) := ∀ A : Finset ι, BaireOne (f ∘ embed A)
lemma local_of_global {f : E ι→ℝ} (h : BaireOne f) : localBaire f :=
  fun A => h.comp (embed_cont A)
end
end Mykh
