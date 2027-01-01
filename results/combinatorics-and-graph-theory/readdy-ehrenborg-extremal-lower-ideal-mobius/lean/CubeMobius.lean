import CubeRank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Option

noncomputable section
open Finset
open scoped BigOperators
namespace Readdy
attribute [local instance] Classical.propDecidable

-- The cumulative form of the Möbius recursion uniquely determines the bottom column.
lemma botMu_of_cumulative {P : Type*} [Fintype P] [PartialOrder P] [OrderBot P] [OrderTop P]
    (g : RankData P) (m : P→ℤ) (h0 : m ⊥=1)
    (h : ∀ x : P,x≠⊥ → ∑ y∈univ.filter (fun y=>y≤x),m y=0) : ∀ x,m x=botMu g x := by
  suffices H : ∀ k x,g.ρ x=k→m x=botMu g x from fun x=>H _ x rfl
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x hx
    by_cases he : x=⊥
    · subst x; rw [h0,botMu_bot]
    have heq : univ.filter (fun y:P=>y≤x) = insert x (univ.filter (fun y=>y<x)) := by
      ext y
      simp only [mem_filter,mem_univ,true_and,mem_insert]
      exact le_iff_eq_or_lt
    have H := h x he
    rw [heq,sum_insert (by simp)] at H
    rw [botMu_rec,if_neg he]
    have HH : ∑ y∈univ.filter (fun y:P=>y<x),m y = ∑ y∈univ.filter (fun y:P=>y<x),botMu g y := by
      apply sum_congr rfl; intro y hy
      exact ih _ (hx ▸ g.strict ((mem_filter.mp hy).2)) y rfl
    rw [HH] at H
    omega

variable {r n : ℕ}

def coordVal (r : ℕ) (s : Symbol r) : ℤ := if s=Symbol.star then -((r:ℤ)-1) else 1

def symbolEquiv (r : ℕ) : Option (Fin r) ≃ Symbol r where
  toFun := fun a=>a.elim Symbol.star Symbol.color
  invFun := fun a=>match a with | Symbol.star=>none | Symbol.color c=>some c
  left_inv := by intro a; cases a <;> rfl
  right_inv := by intro a; cases a <;> rfl

lemma coordSum (s : Symbol r) : ∑ a∈univ.filter (fun a=>a≤s),coordVal r a=1 := by
  cases s with
  | color c =>
    have he : univ.filter (fun a : Symbol r=>a≤Symbol.color c)={Symbol.color c} := by
      ext x; simp [symbol_le_iff]
    rw [he,sum_singleton]; simp [coordVal]
  | star =>
    have he : univ.filter (fun a : Symbol r=>a≤Symbol.star)=univ := by ext a; simp [symbol_le_iff]
    rw [he,←Equiv.sum_comp (symbolEquiv r) (coordVal r),Fintype.sum_option]
    simp [symbolEquiv,coordVal]

lemma stringSum (f : String r n) :
    ∑ g∈univ.filter (fun g=>g≤f), ∏ i,coordVal r (g i) = 1 := by
  classical
  have he : univ.filter (fun g : String r n=>g≤f)=Fintype.piFinset (fun i=>univ.filter (fun a=>a≤f i)) := by
    ext g; simp [Fintype.mem_piFinset,Pi.le_def]
  rw [he,←Finset.prod_univ_sum]
  simp_rw [coordSum]
  simp

def cubeColumn (r n : ℕ) : Cube r n→ℤ
  | none => 1
  | some f => -∏ i,coordVal r (f i)

lemma cubeColumn_sum (f : String r n) :
    ∑ y∈univ.filter (fun y : Cube r n=>y≤(f:Cube r n)),cubeColumn r n y=0 := by
  rw [sum_filter]
  let F : Cube r n→ℤ := fun y=>if y≤(f:Cube r n) then cubeColumn r n y else 0
  change (∑ y : Option (String r n),F y)=0
  rw [Fintype.sum_option]
  have he : (∑ x : String r n,F (some x)) =
      -∑ g∈univ.filter (fun g=>g≤f),∏ i,coordVal r (g i) := by
    rw [sum_filter,←sum_neg_distrib]
    apply sum_congr rfl; intro x hx
    change (if (x:Cube r n)≤(f:Cube r n) then -(∏ i,coordVal r (x i)) else 0) = _
    by_cases h : x≤f
    · rw [if_pos (WithBot.coe_le_coe.mpr h),if_pos h]
    · rw [if_neg (fun H=>h (WithBot.coe_le_coe.mp H)),if_neg h,neg_zero]
  rw [he,stringSum]
  change (if (⊥ : Cube r n)≤(f:Cube r n) then 1 else 0) + -1=0
  simp

lemma actual_cubeColumn (x : Cube r n) : botMu (cubeData r n) x=cubeColumn r n x := by
  symm
  apply botMu_of_cumulative (cubeData r n) (cubeColumn r n) rfl
  intro y hy
  cases y using WithBot.recBotCoe with
  | bot => exact (hy rfl).elim
  | coe f =>
    convert cubeColumn_sum f using 2
    ext z; simp

lemma cubeColumn_coe (f : String r n) : cubeColumn r n (f:Cube r n)=
    (-1:ℤ)^(starCount f+1)*((r:ℤ)-1)^starCount f := by
  change -(∏ i,coordVal r (f i)) = _
  unfold coordVal starCount stars
  rw [Finset.prod_ite]
  simp only [prod_const,prod_const_one,mul_one,one_pow]
  rw [neg_pow,pow_succ (-1:ℤ)]
  ring

end Readdy
