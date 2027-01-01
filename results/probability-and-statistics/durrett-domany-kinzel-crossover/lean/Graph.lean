import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
namespace DK
open Set
inductive Env where
 | left | right | both
 deriving DecidableEq
instance : Fintype Env := ⟨{.left, .right, .both}, by intro x; cases x <;> simp⟩
abbrev Row := ℤ → Env
abbrev Medium := ℕ → Row
abbrev Keep := ℕ → ℤ → Bool
def allow : Env → Bool → Prop
 | .left, b => b = false
 | .right, b => b = true
 | .both, _ => True
def go (x : ℤ) (b : Bool) : ℤ := x + if b then 1 else 0
def reach (A : Medium) (K : Keep) (s : ℕ) (S : Set ℤ) : Set ℤ :=
 {y | ∃ x ∈ S, ∃ b : Bool, K s x = true ∧ allow (A s x) b ∧ y = go x b}
def alive : Keep := fun _ _ => true
def run (A : Medium) (K : Keep) (s : ℕ) (S : Set ℤ) : ℕ → Set ℤ
 | 0 => S
 | t+1 => reach A K (s+t) (run A K s S t)
lemma reach_mono (A : Medium) (K L : Keep) (s : ℕ) {S T : Set ℤ}
 (h : S ⊆ T) (hk : ∀ x, K s x = true → L s x = true) :
 reach A K s S ⊆ reach A L s T := by
 rintro y ⟨x,hx,b,hb,ha,rfl⟩
 exact ⟨x,h hx,b,hk x hb,ha,rfl⟩
lemma run_mono (A : Medium) (K L : Keep) (s : ℕ) {S T : Set ℤ}
 (h : S ⊆ T) (hk : ∀ i x, K i x = true → L i x = true) (t : ℕ) :
 run A K s S t ⊆ run A L s T t := by
 induction t with
 | zero => exact h
 | succ t ih => exact reach_mono A K L (s+t) ih (hk _)
lemma reach_empty (A : Medium) (K : Keep) (s : ℕ) :
 reach A K s ∅ = ∅ := by ext x; simp [reach]
lemma run_empty (A : Medium) (K : Keep) (s t : ℕ) :
 run A K s ∅ t = ∅ := by
 induction t with
 | zero => rfl
 | succ t ih => simp [run,ih,reach_empty]
lemma run_add (A : Medium) (K : Keep) (s : ℕ) (S : Set ℤ) (t u : ℕ) :
 run A K s S (t+u) = run A K (s+t) (run A K s S t) u := by
 induction u with
 | zero => rfl
 | succ u ih =>
   change reach A K (s+(t+u)) (run A K s S (t+u)) = reach A K ((s+t)+u) (run A K (s+t) (run A K s S t) u)
   rw [ih,Nat.add_assoc]
lemma reach_iUnion {ι : Type*} (A : Medium) (K : Keep) (s : ℕ) (S : ι → Set ℤ) :
 reach A K s (⋃ i,S i) = ⋃ i, reach A K s (S i) := by
 ext y; simp only [reach,mem_setOf_eq,mem_iUnion]; aesop
lemma run_iUnion {ι : Type*} (A : Medium) (K : Keep) (s t : ℕ) (S : ι → Set ℤ) :
 run A K s (⋃ i,S i) t = ⋃ i, run A K s (S i) t := by
 induction t with
 | zero => rfl
 | succ t ih => simp only [run,ih,reach_iUnion]
lemma reach_finite (A : Medium) (K : Keep) (s : ℕ) {S : Set ℤ} (h : S.Finite) :
 (reach A K s S).Finite := by
 apply (h.union (h.image (fun x : ℤ => x+1))).subset
 rintro y ⟨x,hx,b,hk,ha,rfl⟩
 cases b
 · exact Or.inl (by simpa [go] using hx)
 · exact Or.inr ⟨x,hx,rfl⟩
lemma run_finite (A : Medium) (K : Keep) (s t : ℕ) {S : Set ℤ} (h : S.Finite) :
 (run A K s S t).Finite := by induction t with
 | zero => exact h
 | succ t ih => exact reach_finite A K _ ih

def loStep (A : Row) (x : ℤ) : ℤ := go x (A x == .right)
def hiStep (A : Row) (x : ℤ) : ℤ := go x (!(A x == .left))
lemma go_bounds (A : Row) (x : ℤ) (b : Bool) (h : allow (A x) b) :
 loStep A x ≤ go x b ∧ go x b ≤ hiStep A x := by
 cases e : A x <;> cases b <;> simp_all [loStep,hiStep,go,allow]
lemma lo_mono (A : Row) : Monotone (loStep A) := by
 intro x y h
 by_cases e : x=y
 · simp [e]
 · have hxy : x+1 ≤ y := by omega
   unfold loStep go
   split <;> split <;> omega
lemma hi_mono (A : Row) : Monotone (hiStep A) := by
 intro x y h
 by_cases e : x=y
 · simp [e]
 · have hxy : x+1 ≤ y := by omega
   unfold hiStep go
   split <;> split <;> omega
def low (A : Medium) (s : ℕ) (x : ℤ) : ℕ → ℤ
 | 0 => x
 | t+1 => loStep (A (s+t)) (low A s x t)
def high (A : Medium) (s : ℕ) (x : ℤ) : ℕ → ℤ
 | 0 => x
 | t+1 => hiStep (A (s+t)) (high A s x t)
lemma envelope_bounds (A : Medium) (K : Keep) (s t : ℕ) (S : Set ℤ) (l r : ℤ)
 (h : S ⊆ Icc l r) :
 run A K s S t ⊆ Icc (low A s l t) (high A s r t) := by
 induction t with
 | zero => exact h
 | succ t ih =>
   rintro y ⟨x,hx,b,hk,ha,rfl⟩
   have h' := ih hx
   exact ⟨(lo_mono _ h'.1).trans (go_bounds _ _ _ ha).1,
          (go_bounds _ _ _ ha).2.trans (hi_mono _ h'.2)⟩
lemma kill_at_common (A : Medium) (K : Keep) (s t : ℕ) (x : ℤ)
 (h : low A s x t = high A s x t) (hk : K (s+t) (low A s x t) = false) :
 run A K s {x} (t+1) = ∅ := by
 apply eq_empty_iff_forall_notMem.mpr
 rintro y ⟨z,hz,b,hb,ha,rfl⟩
 have hs : ({x}:Set ℤ) ⊆ Icc x x := by simp
 have hz' := envelope_bounds A K s t _ x x hs hz
 have he : z = low A s x t := le_antisymm (h ▸ hz'.2) hz'.1
 rw [he,hk] at hb
 contradiction
lemma kill_no_later (A : Medium) (K : Keep) (s t u : ℕ) (x : ℤ)
 (h : low A s x t = high A s x t) (hk : K (s+t) (low A s x t) = false) :
 run A K s {x} (t+1+u) = ∅ := by
 rw [run_add,kill_at_common A K s t x h hk,run_empty]
end DK
