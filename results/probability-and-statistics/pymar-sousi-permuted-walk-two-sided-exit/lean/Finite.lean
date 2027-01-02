import Chain
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace PS
variable {S : Type*}

-- Run through a finite word in chronological order, starting with coordinate zero.
def finiteRun (step : S→Bool→S) (s : S) : (n : ℕ) → (Fin n→Bool) → S
  | 0, _ => s
  | n+1, w => finiteRun step (step s (w 0)) n (Fin.tail w)

def initialBits (n : ℕ) (ω : ℕ→Bool) : Fin n→Bool := fun j=>ω j.val

def run (step : S→Bool→S) (s : S) (ω : ℕ→Bool) (n : ℕ) : S := finiteRun step s n (initialBits n ω)

@[simp] theorem run_zero (step : S→Bool→S) (s : S) (ω : ℕ→Bool) : run step s ω 0=s := rfl

theorem finiteRun_snoc (step : S→Bool→S) (s : S) (n : ℕ) (w : Fin (n+1)→Bool) :
    finiteRun step s (n+1) w=step (finiteRun step s n (fun i=>w i.castSucc)) (w (Fin.last n)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [finiteRun,ih]
    change step (finiteRun step (step s (w 0)) n (fun i=>Fin.tail w i.castSucc)) (Fin.tail w (Fin.last n)) =
      step (finiteRun step (step s (w ((0:Fin (n+1)).castSucc))) n (Fin.tail (fun i=>w i.castSucc))) (w (Fin.last (n+1)))
    rfl

theorem run_succ (step : S→Bool→S) (s : S) (ω : ℕ→Bool) (n : ℕ) :
    run step s ω (n+1)=step (run step s ω n) (ω n) := by
  unfold run
  rw [finiteRun_snoc]
  rfl

theorem finiteRun_sum (step : S→Bool→S) (g : S→ℝ) (s : S) (n : ℕ) :
    ∑ w : Fin n→Bool,g (finiteRun step s n w) = (2:ℝ)^n*avg step g n s := by
  induction n generalizing s with
  | zero => simp [finiteRun,avg]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1)=>Bool)
    calc
      _ = ∑ p : Bool × (Fin n→Bool),g (finiteRun step s (n+1) (e p)) := (Equiv.sum_comp e _).symm
      _ = ∑ b : Bool,∑ w : Fin n→Bool,g (finiteRun step (step s b) n w) := by
        rw [Fintype.sum_prod_type]
        simp [e,Fin.consEquiv,finiteRun]
      _ = ∑ b : Bool,(2:ℝ)^n*avg step g n (step s b) := by simp_rw [ih]
      _ = _ := by
        rw [show (univ : Finset Bool)={false,true} by decide]
        simp [avg,next,pow_succ]
        ring

theorem run_stays (step : S→Bool→S) (hit : S→Prop) (habs : ∀ s,hit s→∀ b,step s b=s)
    (s : S) (ω : ℕ→Bool) (a b : ℕ) (hab : a≤b) (ha : hit (run step s ω a)) :
    run step s ω b=run step s ω a := by
  induction b,hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih => rw [run_succ,ih,habs _ ha]

end PS
