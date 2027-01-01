import Coords
import Assemble
import Mobius
import Mathlib.Tactic.Ring

open Set Filter Topology
open scoped BigOperators
namespace Mykh
noncomputable section
variable {ι : Type*} [LinearOrder ι]
def mon {d : ℕ} (β : ι) (v : Fin d→Iic β) (a : E ι) : ℝ :=
  val a β * ∏ j, val a (v j).val

def sumA (A : Finset ι) (d : ℕ) (c : (β : ι)→(Fin d→Iic β)→ℝ) (a : E ι) : ℝ :=
  ∑ β∈A,∑ v∈tuples A β d,c β v*mon β v a

def polyA (A : Finset ι) (D : ℕ) (c0 : ℝ) (c : Words ι) (a : E ι) : ℝ :=
  c0+∑ d∈Finset.range D,sumA A d (c d) a

lemma letters_subset {A : Finset ι} {d : ℕ} {β : ι} {v : Fin d→Iic β}
    (hb : β∈A) (hv : v∈tuples A β d) : letters β v ⊆ A := by
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl|h
  · exact hb
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
  exact (tuples_mem _ _ _ _).mp hv j

lemma tuples_mono {A S : Finset ι} (h : A⊆S) (β : ι) (d : ℕ) :
    tuples A β d ⊆ tuples S β d := by
  intro v hv
  exact (tuples_mem _ _ _ _).mpr (fun j => h ((tuples_mem _ _ _ _).mp hv j))

lemma mon_trunc {d : ℕ} (B : Finset ι) (β : ι) (v : Fin d→Iic β) (a : E ι) :
    mon β v (trunc B a) = if letters β v ⊆ B then mon β v a else 0 := by
  classical
  by_cases h : letters β v⊆B
  · rw [if_pos h]
    unfold mon
    have hb : β∈B := h (by simp [letters])
    rw [val_trunc,if_pos hb]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have hj' : (v j).val∈B := h (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
    rw [val_trunc,if_pos hj']
  · rw [if_neg h]
    obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp h
    rcases Finset.mem_insert.mp hi with rfl|hv
    · simp [mon,val_trunc,hn]
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    unfold mon
    have H : val (trunc B a) (v j).val = 0 := by simp [val_trunc,hn]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) H,mul_zero]

lemma mon_zero_outside {d : ℕ} {β : ι} {v : Fin d→Iic β} (a : E ι)
    (h : ¬ letters β v⊆support a) : mon β v a=0 := by
  have H := mon_trunc (support a) β v a
  simpa [trunc_eq _ _ Subset.rfl,h] using H

lemma hpoly_sumA (d : ℕ) (c : (β : ι)→(Fin d→Iic β)→ℝ) (a : E ι) :
    HPoly d c a = sumA (support a) d c a := by
  unfold HPoly sumA
  apply Finset.sum_congr rfl
  intro β hb
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun v _ => by unfold mon; ring)

lemma sumA_supported (A : Finset ι) (d : ℕ) (c : (β : ι)→(Fin d→Iic β)→ℝ)
    (hc : ∀ β v, letters β v ≠ A → c β v=0) (a : E ι) (ha : A⊆support a) :
    sumA A d c a = HPoly d c a := by
  rw [hpoly_sumA]
  unfold sumA
  calc
    _ = ∑ β∈A,∑ v∈tuples (support a) β d,c β v*mon β v a := by
      apply Finset.sum_congr rfl
      intro β hb
      apply Finset.sum_subset (tuples_mono ha β d)
      intro v hv hnot
      have hh : letters β v ≠ A := by
        intro he
        apply hnot
        apply (tuples_mem _ _ _ _).mpr
        intro j
        rw [← he]
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,by simp,rfl⟩)
      simp [hc β v hh]
    _ = _ := by
      apply Finset.sum_subset ha
      intro β hb hn
      apply Finset.sum_eq_zero
      intro v hv
      have hh : letters β v≠A := fun e => hn (e ▸ Finset.mem_insert_self _ _)
      simp [hc β v hh]

lemma sumA_extend (A : Finset ι) (d : ℕ) (c : (β : ι)→(Fin d→Iic β)→ℝ)
    (a : E ι) (h : support a ⊆ A) : HPoly d c a = sumA A d c a := by
  rw [hpoly_sumA]
  unfold sumA
  calc
    _ = ∑ β∈support a,∑ v∈tuples A β d,c β v*mon β v a := by
      apply Finset.sum_congr rfl
      intro β hb
      apply Finset.sum_subset (tuples_mono h β d)
      intro v hv hn
      have H : ¬ letters β v⊆support a := by
        intro H
        apply hn
        apply (tuples_mem _ _ _ _).mpr
        intro j
        exact H (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,by simp,rfl⟩))
      simp [mon_zero_outside a H]
    _ = _ := by
      apply Finset.sum_subset h
      intro β hb hn
      apply Finset.sum_eq_zero
      intro v _
      have H : ¬ letters β v⊆support a := fun e => hn (e (Finset.mem_insert_self _ _))
      simp [mon_zero_outside a H]

/-- Ordinary finite-coordinate polynomial approximation in the explicit
max-first monomial encoding. Every nonconstant coordinate monomial is
a monomial of this form by selecting one largest index as first factor. -/
def WeierstrassInput (ι : Type*) [LinearOrder ι] : Prop :=
  ∀ (A : Finset ι) (g : (A→ℝ) → ℝ), Continuous g →
    ∀ R ε : ℝ, 0 < R → 0 < ε →
      ∃ (D : ℕ) (c0 : ℝ) (c : Words ι),
        ∀ x : A→ℝ, (∀ i, |x i| ≤ R) →
          |polyA A D c0 c (embed A x) - g x| ≤ ε
end
end Mykh
