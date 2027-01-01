import Base
import Coordinates
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.FieldSimp
open Set Filter Finset Polynomial
open scoped ENNReal NNReal Topology
namespace Bourhim
noncomputable section

def polyPart (c : ℕ→ℂ) (n : ℕ) : ℂ[X] := ∑ k∈range (n+1), C (c k)*X^k
lemma eval_partial (c : ℕ→ℂ) (n : ℕ) (z : ℂ) :
    (polyPart c n).eval z=∑ k∈range (n+1),c k*z^k := by simp [polyPart,eval_finsetSum]
lemma coeff_partial (c : ℕ→ℂ) (n k : ℕ) :
    (polyPart c n).coeff k=if k≤n then c k else 0 := by
  unfold polyPart
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hk : k≤n
  · rw [if_pos hk,Finset.sum_eq_single k]
    · simp
    · intro b hb hne; simp [Ne.symm hne]
    · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro i hi
    have H : i≠k := by intro he; subst i; exact hk (by have := Finset.mem_range.mp hi; omega)
    simp [Ne.symm H]

namespace Weights
variable (W : Weights)
def minus (z : ℂ) : H →L[ℂ] H := W.S - z • 1
lemma minus_apply (z : ℂ) (x : H) : W.minus z x = W.S x-z • x := rfl
lemma minus_zero (z : ℂ) (x : H) : W.minus z x 0= -z*x 0 := by
  rw [minus_apply,lp.coeFn_sub,lp.coeFn_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,W.S_zero]
  ring
lemma minus_succ (z : ℂ) (x : H) (n : ℕ) :
    W.minus z x (n+1)=(W.w n:ℂ)*x n-z*x (n+1) := by
  rw [minus_apply,lp.coeFn_sub,lp.coeFn_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,W.S_succ]
lemma minus_inj (z : ℂ) : Function.Injective (W.minus z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h0 := congrArg (fun y : H=>y 0) hx
  simp only [minus_zero,lp.coeFn_zero,Pi.zero_apply] at h0
  have hs (n : ℕ) : (W.w n:ℂ)*x n-z*x (n+1)=0 := by
    have h := congrArg (fun y : H=>y (n+1)) hx
    simpa only [minus_succ,lp.coeFn_zero,Pi.zero_apply] using h
  have hw (n : ℕ) : (W.w n:ℂ)≠0 := by exact_mod_cast (W.pos n).ne'
  apply lp.ext
  funext n
  exact ShiftCoord.trivial_kernel (fun n=>(W.w n:ℂ)) x hw z h0 hs n

def coef (x : H) (n : ℕ) : ℂ := x n/(W.beta n:ℂ)
lemma coef_eq_zero (x : H) (n : ℕ) : W.coef x n=0 ↔ x n=0 := by
  unfold coef
  have h : (W.beta n:ℂ)≠0 := by exact_mod_cast (W.beta_pos n).ne'
  rw [div_eq_zero_iff,or_iff_left h]

lemma coordinate (x y : H) {z : ℂ} (h : W.minus z y=x) (n : ℕ) :
    (W.beta n:ℂ)*(polyPart (W.coef x) n).eval z= -(z^(n+1)*y n) := by
  have h0 : -z*y 0=x 0 := by have H := congrArg (fun y:H=>y 0) h; simpa only [minus_zero] using H
  have hs (k : ℕ) : (W.w k:ℂ)*y k-z*y (k+1)=x (k+1) := by
    have H := congrArg (fun y:H=>y (k+1)) h
    simpa only [minus_succ] using H
  have hb (n : ℕ) : (W.beta (n+1):ℂ)=(W.w n:ℂ)*(W.beta n:ℂ) := by
    rw [W.beta_succ,Complex.ofReal_mul,mul_comm]
  have hn (n : ℕ) : (W.beta n:ℂ)≠0 := by exact_mod_cast (W.beta_pos n).ne'
  rw [eval_partial]
  exact ShiftCoord.partial_sum (fun n=>(W.beta n:ℂ)) (fun n=>(W.w n:ℂ)) x y z hb hn h0 hs n

def formalSol (x : H) (z : ℂ) (n : ℕ) : ℂ :=
  -((W.beta n:ℂ)*(polyPart (W.coef x) n).eval z / z^(n+1))
lemma formalSol_eq (x y : H) {z : ℂ} (hz : z≠0) (h : W.minus z y=x) (n : ℕ) :
    W.formalSol x z n=y n := by
  unfold formalSol
  rw [W.coordinate x y h n]
  field_simp
  <;> ring

def LocalRes (x : H) : Set ℂ :=
  {z | ∃ d>0, ∃ g : ℂ→H, DifferentiableOn ℂ g (Metric.ball z d) ∧
     ∀ w∈Metric.ball z d,W.minus w (g w)=x}
def LocalSpec (x : H) : Set ℂ := (W.LocalRes x)ᶜ
def Fat : Prop := ∀ x:H, x≠0 → W.LocalSpec x=spectrum ℂ W.S
def CondC : Prop := ∀ F : Set ℂ, IsClosed F → IsClosed {x : H | W.LocalSpec x ⊆ F}

lemma local_open (x : H) : IsOpen (W.LocalRes x) := by
  rw [Metric.isOpen_iff]
  rintro z ⟨d,hd,g,hg,he⟩
  refine ⟨d,hd,?_⟩
  intro w hw
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball w hw
  exact ⟨ε,hε,g,hg.mono hsub,fun t ht=>he t (hsub ht)⟩
lemma local_closed (x : H) : IsClosed (W.LocalSpec x) := (W.local_open x).isClosed_compl
lemma local_zero : W.LocalSpec 0=∅ := by
  ext z
  have H : z∈W.LocalRes 0 := ⟨1,by norm_num,fun _=>0,differentiableOn_const 0,fun w _=>map_zero _⟩
  simp [LocalSpec,H]
lemma fat_C (h : W.Fat) : W.CondC := by
  intro F hF
  by_cases hs : spectrum ℂ W.S⊆F
  · have H : {x : H | W.LocalSpec x⊆F}=univ := by
      ext x
      by_cases hx : x=0
      · simp [hx,W.local_zero]
      · simp [h x hx,hs]
    rw [H]; exact isClosed_univ
  · have H : {x : H | W.LocalSpec x⊆F}={0} := by
      ext x
      by_cases hx : x=0
      · simp [hx,W.local_zero]
      · simp [h x hx,hs,hx]
    rw [H]; exact isClosed_singleton

end Weights
end
end Bourhim
