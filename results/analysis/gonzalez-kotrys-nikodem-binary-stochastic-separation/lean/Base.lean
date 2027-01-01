import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset Set Finsupp
noncomputable section
namespace StochSep

variable {E M : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup M] [Module ℝ M]
abbrev Weight (E : Type*) := E→₀ℝ
def mass : Weight E →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (fun _ : E=> (1:ℝ))
def center : Weight E →ₗ[ℝ] E := Finsupp.linearCombination ℝ id
def avg (Y : E→M) : Weight E →ₗ[ℝ] M := Finsupp.linearCombination ℝ Y

theorem mass_eq (f : Weight E) : mass f=∑ i∈f.support,f i := by
  simp [mass,Finsupp.linearCombination_apply,Finsupp.sum]
theorem center_eq (f : Weight E) : center f=∑ i∈f.support,f i • i := by
  simp [center,Finsupp.linearCombination_apply,Finsupp.sum]
theorem avg_eq (Y : E→M) (f : Weight E) : avg Y f=∑ i∈f.support,f i • Y i := rfl
theorem avg_eval {Ω : Type*} (Y : E→Ω→ℝ) (f : Weight E) (ω : Ω) :
    avg Y f ω=∑ i∈f.support,f i*Y i ω := by
  simp [avg_eq,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem mass_extended (f : Weight E) (s : Finset E) (hs : f.support⊆s) :
    mass f=∑ i∈s,f i := by
  rw [mass_eq]
  exact Finset.sum_subset hs (fun i _ h=>Finsupp.notMem_support_iff.1 h)
theorem center_extended (f : Weight E) (s : Finset E) (hs : f.support⊆s) :
    center f=∑ i∈s,f i • i := by
  rw [center_eq]
  exact Finset.sum_subset hs (fun i _ h=>by rw [Finsupp.notMem_support_iff.1 h,zero_smul])
theorem avg_extended (Y : E→M) (f : Weight E) (s : Finset E) (hs : f.support⊆s) :
    avg Y f=∑ i∈s,f i • Y i := by
  rw [avg_eq]
  exact Finset.sum_subset hs (fun i _ h=>by rw [Finsupp.notMem_support_iff.1 h,zero_smul])

structure Valid (D : Set E) (f : Weight E) : Prop where
  nonneg : ∀ i, 0≤f i
  sum_one : mass f=1
  points : ∀ i∈f.support, i∈D

theorem Valid.pos {D : Set E} {f : Weight E} (h : Valid D f) {i : E} (hi : i∈f.support) : 0<f i :=
  lt_of_le_of_ne (h.nonneg i) (Finsupp.mem_support_iff.1 hi).symm

theorem Valid.center_mem {D : Set E} (hD : Convex ℝ D) {f : Weight E} (h : Valid D f) :
    center f∈D := by
  rw [center_eq]
  exact hD.sum_mem (fun i _=>h.nonneg i) (mass_eq f ▸ h.sum_one) h.points

theorem Valid.nonempty {D : Set E} {f : Weight E} (h : Valid D f) : f.support.Nonempty := by
  by_contra hn
  have E : f.support=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  have H := h.sum_one
  rw [mass_eq,E,sum_empty] at H
  exact zero_ne_one H

theorem valid_single {D : Set E} {t : E} (ht : t∈D) : Valid D (Finsupp.single t (1:ℝ)) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro i; simp [Finsupp.single_apply]; split <;> norm_num
  · simp [mass]
  · intro i hi
    have H : i=t := by simpa [Finsupp.mem_support_iff,Finsupp.single_apply] using hi
    rwa [H]

theorem center_single (t : E) : center (Finsupp.single t (1:ℝ))=t := by simp [center]
theorem avg_single (Y : E→M) (t : E) : avg Y (Finsupp.single t (1:ℝ))=Y t := by simp [avg]

def blend (θ : ℝ) (f g : Weight E) := θ • f+(1-θ) • g

theorem blend_apply (θ : ℝ) (f g : Weight E) (i : E) :
    blend θ f g i=θ*f i+(1-θ)*g i := by simp [blend,Finsupp.smul_apply,smul_eq_mul]

theorem blend_valid {D : Set E} {f g : Weight E} (hf : Valid D f) (hg : Valid D g)
    {θ : ℝ} (hθ : 0≤θ) (hθ1 : θ≤1) : Valid D (blend θ f g) := by
  refine ⟨?_,?_,?_⟩
  · intro i; rw [blend_apply]
    exact add_nonneg (mul_nonneg hθ (hf.nonneg i)) (mul_nonneg (sub_nonneg.mpr hθ1) (hg.nonneg i))
  · simp [blend,map_add,map_smul,hf.sum_one,hg.sum_one,smul_eq_mul]
  · intro i hi
    by_cases h : i∈f.support
    · exact hf.points i h
    · have h2 : i∈g.support := by
        by_contra h2
        have h0 := Finsupp.notMem_support_iff.1 h
        have h1 := Finsupp.notMem_support_iff.1 h2
        have he := Finsupp.mem_support_iff.1 hi
        rw [blend_apply,h0,h1,mul_zero,mul_zero,add_zero] at he
        exact he rfl
      exact hg.points i h2

theorem blend_center (θ : ℝ) (f g : Weight E) :
    center (blend θ f g)=θ • center f+(1-θ) • center g := by simp [blend,map_add,map_smul]
theorem blend_avg (Y : E→M) (θ : ℝ) (f g : Weight E) :
    avg Y (blend θ f g)=θ • avg Y f+(1-θ) • avg Y g := by simp [blend,map_add,map_smul]
theorem blend_avg_eval {Ω : Type*} (Y : E→Ω→ℝ) (θ : ℝ) (f g : Weight E) (ω : Ω) :
    avg Y (blend θ f g) ω=θ*avg Y f ω+(1-θ)*avg Y g ω := by
  rw [blend_avg]; rfl

end StochSep
