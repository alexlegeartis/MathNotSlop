import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
open scoped BigOperators
open Set Function
namespace Kontorovich
noncomputable section

abbrev Weight (X : Type*) := X→ℝ

def Valid {X : Type*} [Fintype X] (w : Weight X) : Prop :=
  (∀x,0≤w x)∧∑x,w x=1

def FullSupport {X : Type*} [Fintype X] (w : Weight X) : Prop :=
  Valid w ∧ ∀x,0<w x

/-- Finite expectations, probabilities and pushforward weights are literal
real sums, as in the source's finite-alphabet conjectures. -/
def expect {X : Type*} [Fintype X] (w : Weight X) (f : X→ℝ) : ℝ :=
  ∑x,w x*f x

def mass {X : Type*} [Fintype X] (w : Weight X) (A : Set X) : ℝ := by
  classical
  exact ∑x,if x∈A then w x else 0

def pushWeight {X Y : Type*} [Fintype X] (w : Weight X) (f : X→Y) (y : Y) : ℝ :=
  mass w {x|f x=y}

def productWeight {I X : Type*} [Fintype I] (w : I→Weight X) (x : I→X) : ℝ :=
  ∏i,w i (x i)

theorem product_valid {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I] (w : I→Weight X) (hw : ∀i,Valid (w i)) :
    Valid (productWeight w) := by
  refine ⟨fun x=>Finset.prod_nonneg (fun i _=> (hw i).1 _),?_⟩
  unfold productWeight
  rw [←Fintype.prod_sum]
  simp [fun i=>(hw i).2]

theorem product_full {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I] (w : I→Weight X) (hw : ∀i,FullSupport (w i)) :
    FullSupport (productWeight w) :=
  ⟨product_valid w (fun i=>(hw i).1),fun x=>Finset.prod_pos (fun i _=>(hw i).2 _)⟩

theorem expect_mono {X : Type*} [Fintype X] {w : Weight X} (hw : Valid w) {f g : X→ℝ} (h : ∀x,f x≤g x) :
    expect w f≤expect w g :=
  Finset.sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (h x) (hw.1 x))

theorem expect_nonneg {X : Type*} [Fintype X] {w : Weight X} (hw : Valid w) (f : X→ℝ) (hf : ∀x,0≤f x) :
    0≤expect w f :=
  Finset.sum_nonneg (fun x _=>mul_nonneg (hw.1 x) (hf x))

theorem expect_const {X : Type*} [Fintype X] {w : Weight X} (hw : Valid w) (c : ℝ) :
    expect w (fun _=>c)=c := by
  rw [expect,←Finset.sum_mul,hw.2,one_mul]

theorem expect_sub {X : Type*} [Fintype X] (w : Weight X) (f g : X→ℝ) :
    expect w (fun x=>f x-g x)=expect w f-expect w g := by
  simp [expect,mul_sub,Finset.sum_sub_distrib]

theorem expect_sum {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I] (w : Weight X) (f : I→X→ℝ) :
    expect w (fun x=>∑i,f i x)=∑i,expect w (f i) := by
  unfold expect
  simp only [Finset.mul_sum]; rw [Finset.sum_comm]

theorem mass_nonneg {X : Type*} [Fintype X] {w : Weight X} (hw : Valid w) (A : Set X) :
    0≤mass w A := by
  classical
  unfold mass
  exact Finset.sum_nonneg (fun x _=>by by_cases h : x∈A <;> simp [h,hw.1 x])

theorem mass_le_one {X : Type*} [Fintype X] {w : Weight X} (hw : Valid w) (A : Set X) :
    mass w A≤1 := by
  classical
  rw [←hw.2]
  unfold mass
  exact Finset.sum_le_sum (fun x _=>by by_cases h : x∈A <;> simp [h,hw.1 x])

theorem mass_compl {X : Type*} [Fintype X] {w : Weight X} (hw : Valid w) (A : Set X) :
    mass w Aᶜ=1-mass w A := by
  classical
  have H : mass w Aᶜ+mass w A=1 := by
    rw [mass,mass,←Finset.sum_add_distrib,←hw.2]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases h : x∈A <;> simp [h]
  linarith

theorem push_total {X Y : Type*} [Fintype X] [Fintype Y] (w : Weight X) (f : X→Y) :
    ∑y,pushWeight w f y=∑x,w x := by
  classical
  unfold pushWeight mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  simp

theorem push_valid {X Y : Type*} [Fintype X] [Fintype Y] {w : Weight X}
    (hw : Valid w) (f : X→Y) : Valid (pushWeight w f) :=
  ⟨fun y=>mass_nonneg hw _,(push_total w f).trans hw.2⟩

theorem push_const {X Y : Type*} [Fintype X] [DecidableEq Y] {w : Weight X} (hw : Valid w) (z y : Y) :
    pushWeight w (fun _=>z) y=(if z=y then 1 else 0) := by
  classical
  unfold pushWeight mass
  by_cases h : z=y <;> simp [h,hw.2]

theorem push_id {X : Type*} [Fintype X] (w : Weight X) (x : X) :
    pushWeight w id x=w x := by
  classical
  simp [pushWeight,mass]

theorem push_pos_fiber {X Y : Type*} [Fintype X] {w : Weight X} (hw : FullSupport w) (f : X→Y) (x : X) :
    0<pushWeight w f (f x) := by
  classical
  apply lt_of_lt_of_le (hw.2 x)
  unfold pushWeight mass
  have H:=Finset.single_le_sum (f:=fun a=>if f a=f x then w a else 0)
    (fun a _=>by by_cases h : f a=f x <;> simp [h,hw.1.1 a]) (Finset.mem_univ x)
  simpa using H

/-- Product of finite coordinate-fiber sums equals the sum over the
actual product fiber, including zero weights and empty fibers. -/
theorem product_fiber {I X Y : Type*} [Fintype I] [Fintype X] [DecidableEq I]
    (w : I→Weight X) (f : I→X→Y) (z : I→Y) :
    pushWeight (productWeight w) (fun x i=>f i (x i)) z=
      productWeight (fun i=>pushWeight (w i) (f i)) z := by
  classical
  unfold pushWeight productWeight mass
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Set.mem_setOf_eq]
  change (if (fun i=>f i (x i))=z then ∏i,w i (x i) else 0)=
    ∏i,if f i (x i)=z i then w i (x i) else 0
  by_cases h : ∀i,f i (x i)=z i
  · rw [if_pos (funext h)]
    simp [h]
  · have hn : (fun i=>f i (x i))≠z := fun he=>h (congrFun he)
    rw [if_neg hn]
    push_neg at h
    obtain ⟨i,hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

/-- Product expectation of a product of local factors. -/
theorem expect_product {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I] (w f : I→X→ℝ) :
    expect (productWeight w) (fun x=>∏i,f i (x i))=∏i,expect (w i) (f i) := by
  unfold expect productWeight
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl; intro x hx
  rw [Finset.prod_mul_distrib]

theorem expect_one_coord {I X : Type*} [Fintype I] [Fintype X] [DecidableEq I]
    (w : I→Weight X) (hw : ∀i,Valid (w i)) (j : I) (f : X→ℝ) :
    expect (productWeight w) (fun x=>f (x j))=expect (w j) f := by
  let g : I→X→ℝ := fun i=>if i=j then f else fun _=>1
  have H (x : I→X) : ∏i,g i (x i)=f (x j) := by
    rw [Finset.prod_eq_single j]
    · simp [g]
    · intro i hi hne; simp [g,hne]
    · simp
  rw [show (fun x : I→X=>f (x j))=(fun x=>∏i,g i (x i)) from funext (fun x=>(H x).symm),expect_product,
    Finset.prod_eq_single j]
  · simp [g]
  · intro i hi hne; simp [g,hne,expect_const (hw i)]
  · simp

theorem mass_eq_expect {X : Type*} [Fintype X] (w : Weight X) (A : Set X) :
    mass w A=expect w (A.indicator (fun _=>1)) := by
  classical
  unfold mass expect
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : x∈A <;> simp [Set.indicator_apply,h]

end
end Kontorovich
