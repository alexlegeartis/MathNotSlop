import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic
open scoped BigOperators
namespace Winter
noncomputable section
abbrev P2 := ℝ × ℝ
abbrev P3 := ℝ × ℝ × ℝ
def sq2 (a : P2) : ℝ := a.1^2 + a.2^2
def dist2 (a b : P2) : ℝ := (a.1-b.1)^2 + (a.2-b.2)^2
def det2 (a b : P2) : ℝ := a.1*b.2-a.2*b.1
def dist3 (a b : P3) : ℝ :=
  (a.1-b.1)^2 + (a.2.1-b.2.1)^2 + (a.2.2-b.2.2)^2
def det3 (a b c : P3) : ℝ :=
  a.1*(b.2.1*c.2.2-b.2.2*c.2.1) -
  a.2.1*(b.1*c.2.2-b.2.2*c.1) +
  a.2.2*(b.1*c.2.1-b.2.1*c.1)

def edgeCoeff {V : Type*} [DecidableEq V] (a b u v : V) : ℤ :=
  (if u=a ∧ v=b then 1 else 0) - (if u=b ∧ v=a then 1 else 0)

def ClosedTriangles {V I : Type*} [Fintype I] [DecidableEq V]
    (a b c : I → V) : Prop :=
  ∀ u v, ∑ i, (edgeCoeff (a i) (b i) u v +
    edgeCoeff (b i) (c i) u v + edgeCoeff (c i) (a i) u v) = 0

/-- External Gaifullin 2014, Th. 1.7 (arXiv:1210.5408v1 p.4), dimension 3,
    in its oriented cycle version. We use 6 times the signed volume. -/
def SabitovInput : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    (a b c : I → V), ClosedTriangles a b c →
    (∀ i, a i ≠ b i ∧ b i ≠ c i ∧ c i ≠ a i) →
    ∀ (A B C : I → ℝ),
    Set.Finite {v : ℝ | ∃ z : V → P3,
      (∀ i, dist3 (z (a i)) (z (b i)) = A i ∧
        dist3 (z (b i)) (z (c i)) = B i ∧
        dist3 (z (c i)) (z (a i)) = C i) ∧
      v = ∑ i, det3 (z (a i)) (z (b i)) (z (c i))}

theorem edgeCoeff_swap {V : Type*} [DecidableEq V] (a b u v : V) :
    edgeCoeff b a u v = - edgeCoeff a b u v := by
  unfold edgeCoeff
  ring

def susA {m : ℕ} (i : Bool × Fin m) : Bool ⊕ Fin m := Sum.inl i.1
def susB {m : ℕ} (e : Equiv.Perm (Fin m)) (i : Bool × Fin m) : Bool ⊕ Fin m :=
  Sum.inr (if i.1 then i.2 else e i.2)
def susC {m : ℕ} (e : Equiv.Perm (Fin m)) (i : Bool × Fin m) : Bool ⊕ Fin m :=
  Sum.inr (if i.1 then e i.2 else i.2)

theorem suspension_closed {m : ℕ} (e : Equiv.Perm (Fin m)) :
    ClosedTriangles susA (susB e) (susC e) := by
  intro u v
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [susA, susB, susC, Bool.false_eq_true, if_false, if_true,
    Finset.sum_add_distrib]
  have h (b : Bool) : (∑ i : Fin m, edgeCoeff (Sum.inl b) (Sum.inr (e i)) u v) =
      ∑ i : Fin m, edgeCoeff (Sum.inl b) (Sum.inr i) u v :=
    Equiv.sum_comp e (fun i : Fin m => edgeCoeff (Sum.inl b) (Sum.inr i) u v)
  simp_rw [show ∀ i : Fin m, edgeCoeff (Sum.inr (e i)) (Sum.inr i) u v =
        -edgeCoeff (Sum.inr i) (Sum.inr (e i)) u v from fun i => edgeCoeff_swap _ _ _ _,
    show ∀ i : Fin m, edgeCoeff (Sum.inr i) (Sum.inl false) u v =
        -edgeCoeff (Sum.inl false) (Sum.inr i) u v from fun i => edgeCoeff_swap _ _ _ _,
    show ∀ i : Fin m, edgeCoeff (Sum.inr (e i)) (Sum.inl true) u v =
        -edgeCoeff (Sum.inl true) (Sum.inr (e i)) u v from fun i => edgeCoeff_swap _ _ _ _,
    Finset.sum_neg_distrib, h]
  ring

def suspend {m : ℕ} (x : Fin m → P2) (h : ℝ) : Bool ⊕ Fin m → P3
  | Sum.inl b => (0,0,if b then h else -h)
  | Sum.inr i => ((x i).1,(x i).2,0)

theorem suspend_determinant {m : ℕ} (e : Equiv.Perm (Fin m)) (x : Fin m → P2) (h : ℝ) :
    (∑ i : Bool × Fin m, det3 (suspend x h (susA i))
      (suspend x h (susB e i)) (suspend x h (susC e i))) =
      2*h*∑ i, det2 (x i) (x (e i)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have ht (i : Fin m) : det3 (suspend x h (susA (true,i)))
      (suspend x h (susB e (true,i))) (suspend x h (susC e (true,i))) =
      h * det2 (x i) (x (e i)) := by
    simp [det3, det2, suspend, susA, susB, susC]
  have hf (i : Fin m) : det3 (suspend x h (susA (false,i)))
      (suspend x h (susB e (false,i))) (suspend x h (susC e (false,i))) =
      h * det2 (x i) (x (e i)) := by
    simp [det3, det2, suspend, susA, susB, susC]
    ring
  simp_rw [ht, hf, ← Finset.mul_sum]
  ring

/-- The finite signed volumes of the doubled pyramid (scaled by 3). -/
theorem suspension_volumes (sab : SabitovInput) {m : ℕ}
    (e : Equiv.Perm (Fin m)) (he : ∀ i, e i ≠ i)
    (A L : Fin m → ℝ) :
    Set.Finite {v : ℝ | ∃ (x : Fin m → P2) (h : ℝ),
      (∀ i, sq2 (x i)+h^2 = A i) ∧
      (∀ i, dist2 (x i) (x (e i)) = L i) ∧
      v = h * ∑ i, det2 (x i) (x (e i))} := by
  let a : Bool × Fin m → ℝ := fun i => if i.1 then A i.2 else A (e i.2)
  let c : Bool × Fin m → ℝ := fun i => if i.1 then A (e i.2) else A i.2
  have hd : ∀ i : Bool × Fin m, susA i ≠ susB e i ∧
      susB e i ≠ susC e i ∧ susC e i ≠ susA i := by
    rintro ⟨b,i⟩
    cases b <;> simp [susA,susB,susC,he, Ne.symm (he i)]
  have hs := sab susA (susB e) (susC e) (suspension_closed e) hd a (fun i => L i.2) c
  apply (hs.image (fun v => v/2)).subset
  rintro v ⟨x,h,hr,hl,hv⟩
  refine ⟨2*v, ?_, by ring⟩
  refine ⟨suspend x h, ?_, ?_⟩
  · rintro ⟨b,i⟩
    cases b <;> dsimp [suspend,susA,susB,susC,a,c,dist3]
    · have hri := hr i
      have hre := hr (e i)
      have hli := hl i
      unfold sq2 at hri hre
      unfold dist2 at hli
      constructor
      · nlinarith
      constructor <;> nlinarith
    · have hri := hr i
      have hre := hr (e i)
      have hli := hl i
      unfold sq2 at hri hre
      unfold dist2 at hli
      constructor
      · nlinarith
      constructor <;> nlinarith
  · rw [suspend_determinant, hv]
    ring
end
end Winter
