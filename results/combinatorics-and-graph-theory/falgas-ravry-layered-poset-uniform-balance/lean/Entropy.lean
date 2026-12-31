import Layered
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open Finset BigOperators
namespace Layered

variable {s : ℕ} (n : Fin s → ℕ)

noncomputable def whole (S : Finset (Fin s)) : Finset (Coord n) :=
  univ.filter (fun i => i.1 ∈ S)

theorem mem_whole (S : Finset (Fin s)) (i : Coord n) :
    i ∈ whole n S ↔ i.1 ∈ S := by simp [whole]

theorem card_whole (S : Finset (Fin s)) : (whole n S).card = ∑ j ∈ S, n j := by
  classical
  have he : whole n S = S.sigma (fun j => (univ : Finset (Fin (n j)))) := by
    ext i
    simp [whole]
  rw [he,card_sigma]
  simp

def agrees (Q : Finset (Coord n)) (c d : Code n) : Prop :=
  ∀ i ∈ Q, bit n c i = bit n d i

noncomputable def fiber (Q : Finset (Coord n)) (c : Code n) : Finset (Code n) :=
  open Classical in univ.filter (fun d => agrees n Q c d)

theorem mem_fiber (Q : Finset (Coord n)) (c d : Code n) :
    d ∈ fiber n Q c ↔ agrees n Q c d := by
  classical simp [fiber]

theorem self_mem_fiber (Q : Finset (Coord n)) (c : Code n) : c ∈ fiber n Q c := by
  rw [mem_fiber]
  intro i hi
  rfl

theorem agrees_whole (S : Finset (Fin s)) (c d : Code n) :
    agrees n (whole n S) c d ↔ ∀ j ∈ S, labels n c j = labels n d j := by
  classical
  constructor
  · intro h j hj
    ext i
    have e := h ⟨j,i⟩ ((mem_whole n S _).mpr hj)
    simpa [bit] using e
  · intro h i hi
    have e := h i.1 ((mem_whole n S i).mp hi)
    simp [bit,e]

structure Law (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ c, 0 ≤ p c
  total : ∑ c, p c = 1

noncomputable def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : Law Ω where
  p := fun _ => 1 / Fintype.card Ω
  nonneg := fun _ => by positivity
  total := by
    simp only [sum_const,card_univ,nsmul_eq_mul]
    have h : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp

noncomputable def entropy (p : Law (Code n)) (Q : Finset (Coord n)) : ℝ :=
  ∑ c : Code n, -p.p c * Real.log (∑ d ∈ fiber n Q c, p.p d)

noncomputable def objective (p : Law (Code n)) (k : ℝ) (Q : Finset (Coord n)) : ℝ :=
  entropy n p Q - k * Q.card

def UniformBalanced : Prop :=
  ∀ Q : Finset (Coord n), Real.log (count n) * Q.card ≤
    total n * entropy n (uniform (Code n)) Q

theorem entropy_uniform (Q : Finset (Coord n)) :
    entropy n (uniform (Code n)) Q =
      Real.log (count n) - (∑ c : Code n, Real.log ((fiber n Q c).card)) / count n := by
  classical
  have hM : (0 : ℝ) < count n := by unfold count; positivity
  have hF (c : Code n) : (0 : ℝ) < (fiber n Q c).card := by
    exact_mod_cast card_pos.mpr ⟨c,self_mem_fiber n Q c⟩
  simp only [entropy,uniform,card_code,sum_const,nsmul_eq_mul]
  have aux (c : Code n) :
      -(1 / (count n : ℝ)) * Real.log ((fiber n Q c).card * (1 / (count n : ℝ))) =
      Real.log (count n) / (count n : ℝ) - Real.log ((fiber n Q c).card) / count n := by
    rw [mul_one_div,Real.log_div (ne_of_gt (hF c)) (ne_of_gt hM)]
    ring
  simp_rw [aux,sum_sub_distrib,sum_const,card_univ,card_code,nsmul_eq_mul]
  rw [← sum_div]
  field_simp

theorem entropy_empty (p : Law (Code n)) : entropy n p ∅ = 0 := by
  classical
  have hf (c : Code n) : fiber n ∅ c = univ := by ext d; simp [fiber,agrees]
  simp [entropy,hf,p.total]

theorem fiber_full (c : Code n) : fiber n univ c = {c} := by
  classical
  ext d
  rw [mem_fiber,mem_singleton]
  constructor
  · intro h
    have h' : agrees n (whole n univ) c d := by
      simpa [whole] using h
    apply (labels_injective n)
    funext j
    exact ((agrees_whole n univ c d).mp h' j (mem_univ j)).symm
  · rintro rfl
    intro i hi; rfl

theorem entropy_full (p : Law (Code n)) :
    entropy n p univ = ∑ c : Code n, -p.p c * Real.log (p.p c) := by
  simp [entropy,fiber_full]

/- Precise external classical input: finite Shannon set entropy submodularity.
   Its domain is all finite collections of finite-valued variables, here binary
   coordinate functions on the finite sample space Code n. -/
def ShannonSubmodular : Prop :=
  ∀ (p : Law (Code n)) (Q R : Finset (Coord n)),
  entropy n p (Q ∪ R) + entropy n p (Q ∩ R) ≤ entropy n p Q + entropy n p R

end Layered

