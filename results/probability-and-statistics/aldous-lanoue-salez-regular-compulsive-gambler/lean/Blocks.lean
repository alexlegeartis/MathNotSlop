import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Relation
namespace Blocks
variable {B r : ℕ}
abbrev V (B r : ℕ) := Fin B × Bool × Fin r
def nxt (i : Fin B) : Fin B :=
  ⟨if i.val + 1 < B then i.val + 1 else 0, by split <;> omega⟩
def prev (i : Fin B) : Fin B :=
  ⟨if i.val = 0 then B - 1 else i.val - 1, by split <;> omega⟩
@[simp] theorem pn (i : Fin B) : prev (nxt i) = i := by
  apply Fin.ext
  simp only [prev, nxt]
  have := i.isLt
  split_ifs <;> simp_all <;> omega
@[simp] theorem np (i : Fin B) : nxt (prev i) = i := by
  apply Fin.ext
  simp only [prev, nxt]
  have := i.isLt
  split_ifs <;> simp_all <;> omega
def nbr (x : V B r) (j : Fin r) : V B r :=
  (if x.2.2.val = 0 ∧ j.val = 0 then
    (if x.2.1 then prev x.1 else nxt x.1) else x.1, !x.2.1, j)
def Adj (x y : V B r) : Prop := nbr x y.2.2 = y
theorem sym {x y : V B r} (h : Adj x y) : Adj y x := by
  have rev (j : Fin r) : nbr (nbr x j) x.2.2 = x := by
    obtain ⟨i,b,k⟩ := x
    cases b <;> by_cases hk : k.val = 0 <;> by_cases hj : j.val = 0 <;>
      simp [nbr,hk,hj]
  unfold Adj at h ⊢
  have e := rev y.2.2
  rw [h] at e
  exact e
theorem irrefl (x : V B r) : ¬ Adj x x := by
  intro h
  have e : (!x.2.1) = x.2.1 := congrArg (fun z : V B r => z.2.1) (show nbr x x.2.2 = x from h)
  cases h' : x.2.1 <;> simp [h'] at e
def degree (x : V B r) : Fin r ≃ {y : V B r // Adj x y} where
  toFun j := ⟨nbr x j, rfl⟩
  invFun y := y.val.2.2
  left_inv _ := rfl
  right_inv y := Subtype.ext y.property
open Relation
theorem connected (hr : 2 ≤ r) (x y : V B r) : ReflTransGen Adj x y := by
  let u : Fin r := ⟨1, by omega⟩
  let z : Fin r := ⟨0, by omega⟩
  let hub : Fin B → V B r := fun i => (i,false,u)
  have back {v w : V B r} (h : ReflTransGen Adj v w) : ReflTransGen Adj w v := by
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact (ReflTransGen.single (sym e)).trans ih
  have localH (i : Fin B) (b : Bool) (j : Fin r) :
      ReflTransGen Adj (hub i) (i,b,j) := by
    cases b
    · have h : Adj (hub i) (i,true,u) := by simp [Adj,hub,nbr,u]
      have e : Adj (i,true,u) (i,false,j) := by simp [Adj,nbr,u]
      exact (ReflTransGen.single h).tail e
    · exact .single (by simp [Adj,hub,nbr,u])
  have step (i : Fin B) : ReflTransGen Adj (hub i) (hub (nxt i)) := by
    have e : Adj (i,false,z) (nxt i,true,z) := by simp [Adj,nbr,z]
    exact ((localH i false z).tail e).trans (back (localH (nxt i) true z))
  have hb := x.1.isLt
  let o : Fin B := ⟨0, by omega⟩
  have fromO (n : ℕ) (hn : n < B) : ReflTransGen Adj (hub o) (hub ⟨n,hn⟩) := by
    induction n with
    | zero => exact .refl
    | succ n ih =>
      have h : n < B := by omega
      have e : nxt (⟨n,h⟩ : Fin B) = ⟨n+1,hn⟩ := by
        apply Fin.ext
        simp [nxt,hn]
      have p := step ⟨n,h⟩
      rw [e] at p
      exact (ih h).trans p
  have allV (v : V B r) : ReflTransGen Adj (hub o) v :=
    (fromO v.1.val v.1.isLt).trans (localH v.1 v.2.1 v.2.2)
  exact (back (allV x)).trans (allV y)
end Blocks
