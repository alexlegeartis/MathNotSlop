import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
noncomputable section
namespace BL
inductive Vertex (K : Type*) where
  | old : (K × Bool) → Bool → Vertex K
  | a : (K × Bool) → Fin 4 → Vertex K
  | b : (K × Bool) → Fin 4 → Vertex K
  deriving DecidableEq
abbrev Cap (K : Type*) := K × Bool
def opp (j : Cap K) : Cap K := (j.1,!j.2)
def inv : Vertex K → Vertex K
  | .old j s => .old (opp j) (!s)
  | .a j i => .a (opp j) (2-i)
  | .b j i => .b (opp j) (2-i)
def sign (s : Bool) : ℝ := if s then 1 else -1
def parity (i : Fin 4) : ℝ := ![1,-1,1,-1] i
def base (i : Fin 4) : ℝ := ![-1,0,1,0] i
def outer (σ : Equiv.Perm (Cap K)) (j : Cap K) (i : Fin 4) : Vertex K :=
  ![Vertex.old j true,Vertex.old (σ j) true,Vertex.old (σ j) false,Vertex.old j false] i
def nb (σ : Equiv.Perm (Cap K)) : Vertex K → List (Vertex K × ℝ)
  | .old j true => [(.old (σ j) true,27/7),(.old (σ.symm j) true,27/7),(.old j false,1),
      (.a j 0,1),(.a j 3,1),(.a (σ.symm j) 0,1),(.a (σ.symm j) 1,1)]
  | .old j false => [(.old (σ j) false,27/7),(.old (σ.symm j) false,27/7),(.old j true,1),
      (.a j 2,1),(.a j 3,1),(.a (σ.symm j) 1,1),(.a (σ.symm j) 2,1)]
  | .a j i => [(.a j (i-1),1),(.a j (i+1),1),(.b j i,3),
      (outer σ j i,5),(outer σ j (i+1),5)]
  | .b j i => [(.b j (i-1),1/4),(.b j (i+1),1/4),(.a j i,3/2)]
def mass : Vertex K → ℝ
  | .old .. => 5
  | .a .. => 1
  | .b .. => 2
def baseline : Vertex K → ℝ
  | .old _ s => sign s
  | .a _ i => (20/7)*base i
  | .b _ i => (30/7)*base i
def capMode [DecidableEq K] (k : K) (j : Cap K) : ℝ := if j.1=k then sign j.2 else 0
def mode [DecidableEq K] (k : K) : Vertex K → ℝ
  | .old .. => 0
  | .a j i => capMode k j * parity i
  | .b j i => capMode k j * parity i
def label [DecidableEq K] (v : Vertex K) : Option K → ℝ
  | none => baseline v
  | some k => mode k v
lemma sign_neg (s : Bool) : sign (!s) = -sign s := by cases s <;> norm_num [sign]
lemma parity_reflect (i : Fin 4) : parity (2-i) = parity i := by fin_cases i <;> norm_num [parity, Fin.sub_def]
lemma base_reflect (i : Fin 4) : base (2-i) = -base i := by fin_cases i <;> norm_num [base, Fin.sub_def]
lemma parity_ne_zero (i : Fin 4) : parity i ≠ 0 := by fin_cases i <;> norm_num [parity, Fin.sub_def]
lemma sign_ne_zero (s : Bool) : sign s ≠ 0 := by cases s <;> norm_num [sign]
lemma inv_inv (v : Vertex K) : inv (inv v)=v := by
  cases v with
  | old j s => cases j; cases s <;> simp [inv,opp]
  | a j i => cases j; fin_cases i <;> simp [inv,opp] <;> decide
  | b j i => cases j; fin_cases i <;> simp [inv,opp] <;> decide
lemma inv_outer (σ : Equiv.Perm (Cap K)) (hσ : ∀j, σ (opp j)=opp (σ j)) (j : Cap K) (i : Fin 4) :
    inv (outer σ j i) = outer σ (opp j) (3-i) := by
  fin_cases i <;> simp [outer,inv,hσ]
lemma label_antipodal [DecidableEq K] (v : Vertex K) (k : Option K) : label (inv v) k = -label v k := by
  cases k with
  | none => cases v <;> simp [label,baseline,inv,sign_neg,base_reflect] <;> ring
  | some k => cases v <;> simp [label,mode,capMode,inv,opp,sign_neg,parity_reflect] <;> split <;> simp <;> ring
lemma label_nonzero [DecidableEq K] (v : Vertex K) : ∃ k, label v k ≠ 0 := by
  cases v with
  | old j s => exact ⟨none,sign_ne_zero s⟩
  | a j i => exact ⟨some j.1,by simpa [label,mode,capMode] using mul_ne_zero (sign_ne_zero j.2) (parity_ne_zero i)⟩
  | b j i => exact ⟨some j.1,by simpa [label,mode,capMode] using mul_ne_zero (sign_ne_zero j.2) (parity_ne_zero i)⟩
end BL
