import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.OfFn
open Set TopologicalSpace FreeGroup
namespace AVM
noncomputable section
variable {X : Type*}
def letters {n : ℕ} (s : Fin n → Bool) (x : Fin n → X) : List (X×Bool) :=
  List.ofFn (fun i=>(x i,s i))
def word {n : ℕ} (s : Fin n → Bool) (x : Fin n→X) : FreeGroup X :=
  FreeGroup.mk (letters s x)
def letter (s : Bool) (x : X) : FreeGroup X := if s then FreeGroup.of x else (FreeGroup.of x)⁻¹
lemma letter_mk (b : Bool) (x : X) : letter b x=FreeGroup.mk [(x,b)] := by
  cases b <;> rfl
@[simp] lemma letters_zero (s : Fin 0→Bool) (x : Fin 0→X) : letters s x=[] := List.ofFn_zero
@[simp] lemma word_zero (s : Fin 0→Bool) (x : Fin 0→X) : word s x=1 := by rw [word,letters_zero,←FreeGroup.one_eq_mk]
lemma letters_succ {n : ℕ} (s : Fin (n+1)→Bool) (x : Fin (n+1)→X) :
    letters s x=(x 0,s 0)::letters (fun i=>s i.succ) (fun i=>x i.succ) := by
  unfold letters; rw [List.ofFn_succ]
lemma word_succ {n : ℕ} (s : Fin (n+1)→Bool) (x : Fin (n+1)→X) :
    word s x=letter (s 0) (x 0)*word (fun i=>s i.succ) (fun i=>x i.succ) := by
  rw [word,letters_succ,letter_mk,word,FreeGroup.mul_mk]
  rfl
variable [TopologicalSpace X] [TopologicalSpace (FreeGroup X)] [IsTopologicalGroup (FreeGroup X)]
lemma letter_cont (ho : Continuous (FreeGroup.of : X→FreeGroup X)) (b : Bool) :
    Continuous (letter b : X→FreeGroup X) := by
  cases b
  · change Continuous (fun x : X => (FreeGroup.of x)⁻¹); exact ho.inv
  · change Continuous (FreeGroup.of : X→FreeGroup X); exact ho
lemma word_cont (ho : Continuous (FreeGroup.of : X→FreeGroup X)) {n : ℕ} (s : Fin n→Bool) :
    Continuous (word s : (Fin n→X)→FreeGroup X) := by
  induction n with
  | zero =>
    have H : (word s : (Fin 0→X)→FreeGroup X)=fun _=>1 := by funext x; exact word_zero s x
    rw [H]; exact continuous_const
  | succ n ih =>
    have H : (word s : (Fin (n+1)→X)→FreeGroup X)=
        fun x=>letter (s 0) (x 0)*word (fun i=>s i.succ) (fun i=>x i.succ) := funext (word_succ s)
    rw [H]
    exact ((letter_cont ho (s 0)).comp (continuous_apply 0)).mul
      ((ih (fun i=>s i.succ)).comp (continuous_pi fun i=>continuous_apply i.succ))
end
end AVM
