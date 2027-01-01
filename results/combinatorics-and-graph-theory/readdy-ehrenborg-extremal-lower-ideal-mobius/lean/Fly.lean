import Biregular
import Mathlib.Tactic
namespace Readdy.Fly
open Finset
def rk (x : Fin 18) : ℕ := if x.val = 0 then 0 else (x.val-1)/4+1
def wing (x : Fin 18) : ℕ := ((x.val-1)%4)/2
def leB (a b : Fin 18) : Bool :=
  decide (a = b ∨ (rk a < rk b ∧ (a.val = 0 ∨ b.val = 17 ∨ wing a = wing b)))
def before (a b : Fin 18) := univ.filter (fun x : Fin 18 => leB a x = true ∧ leB x b = true ∧ x ≠ b)
def sign (a b : Fin 18) : ℤ := (-1:ℤ)^(rk b-rk a)
def chosen := univ.filter (fun x : Fin 18 => rk x ≤ 1 ∨ (rk x ≤ 3 ∧ wing x = 0))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem reccheck : ∀ a b : Fin 18, leB a b = true → a ≠ b →
    -(∑ x ∈ before a b,sign a x) = sign a b := by decide +kernel
theorem witness : -(∑ x ∈ chosen,sign 0 x) = 3 := by decide +kernel
theorem prefixes : ∀ i : Fin 5,
    (∑ x ∈ univ.filter (fun x : Fin 18 => rk x ≤ i.val), sign 0 x) =
    (if i.val % 2 = 0 then 1 else -3) := by decide +kernel

lemma interval_sign {P : Type} [Fintype P] [PartialOrder P] [OrderBot P] [OrderTop P]
    (g : RankData P) (h : ∀ a b : P, a ≤ b → a ≠ b →
      -(∑ y ∈ predecessors a b, (-1:ℤ)^(g.ρ y-g.ρ a)) = (-1:ℤ)^(g.ρ b-g.ρ a)) :
    Eulerian g := by
  intro a b hab
  induction b using (InvImage.wf g.ρ Nat.lt_wfRel.wf).induction with
  | h b ih =>
    by_cases he : a = b
    · subst b; simp [mobius_self]
    rw [mobiusFrom_rec, if_neg he, ← h a b hab he]
    congr 1
    refine sum_congr rfl ?_
    intro y hy
    exact ih y (g.strict ((mem_predecessors a b y).mp hy).2) ((mem_predecessors a b y).mp hy).1
end Readdy.Fly
