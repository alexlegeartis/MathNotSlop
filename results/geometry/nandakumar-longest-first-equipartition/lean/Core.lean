import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace GreedyCut
open Set Finset Filter
open scoped Topology
abbrev Pt := ℝ × ℝ
def det (x y : Pt) : ℝ := x.1*y.2-x.2*y.1
def mix (a b : Pt) (s : ℝ) : Pt :=
  ((1-s)*a.1+s*b.1,(1-s)*a.2+s*b.2)
def lenSq (x y : Pt) : ℝ := (x.1-y.1)^2+(x.2-y.2)^2
def next {n : ℕ} (i : Fin n) : Fin n := ⟨(i.val+1)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
def edge {n : ℕ} (v : Fin n→Pt) (i : Fin n) (s : ℝ) : Pt := mix (v i) (v (next i)) s
def polygon2 {n : ℕ} (v : Fin n→Pt) : ℝ := ∑ i,det (v i) (v (next i))
def cap2 {n : ℕ} (v : Fin n→Pt) (i j : Fin n) (s t : ℝ) : ℝ :=
  det (edge v i s) (v (next i)) +
  (∑ k ∈ univ.filter (fun k : Fin n=>i<k ∧ k<j), det (v k) (v (next k))) +
  det (v j) (edge v j t) + det (edge v j t) (edge v i s)
def pCoef (a b u : Pt) : ℝ := det (b-a) u
def qCoef (a b v : Pt) : ℝ := det (b-a) v
def zCoef (u v : Pt) : ℝ := det v u
def d2 (x y : Pt) := lenSq x y
def eVec {n : ℕ} (v : Fin n→Pt) (i : Fin n) := v (next i)-v i
theorem mix_eq (a b : Pt) (s : ℝ) : mix a b s = a+s • (b-a) := by
  ext <;> simp [mix] <;> ring
theorem mix_zero (a b : Pt) : mix a b 0=a := by simp [mix_eq]
theorem mix_one (a b : Pt) : mix a b 1=b := by simp [mix_eq]
theorem edge_zero {n} (v : Fin n→Pt) i : edge v i 0=v i := mix_zero _ _
theorem edge_one {n} (v : Fin n→Pt) i : edge v i 1=v (next i) := mix_one _ _
theorem length_nonneg (x y : Pt) : 0≤lenSq x y := by unfold lenSq; positivity
theorem len_eq_zero (x y : Pt) : lenSq x y=0 ↔ x=y := by
  rcases x with ⟨x₁,x₂⟩; rcases y with ⟨y₁,y₂⟩
  simp only [lenSq,Prod.mk.injEq]
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg (x₁-y₁),sq_nonneg (x₂-y₂)]
  · rintro ⟨rfl,rfl⟩; ring
theorem len_symm (x y : Pt) : lenSq x y=lenSq y x := by unfold lenSq; ring
theorem cap_bilin {n} (v : Fin n→Pt) (i j : Fin n) (s t : ℝ) :
    cap2 v i j s t = cap2 v i j 0 0
      + pCoef (v i) (v j) (eVec v i)*s
      + qCoef (v i) (v j) (eVec v j)*t
      + zCoef (eVec v i) (eVec v j)*s*t := by
  unfold cap2 edge pCoef qCoef zCoef eVec det mix
  simp only [Prod.fst_sub,Prod.snd_sub]
  ring
theorem len_formula {n} (v : Fin n→Pt) (i j : Fin n) (s t : ℝ) :
    lenSq (edge v i s) (edge v j t) =
      lenSq ((v i)+s • eVec v i) ((v j)+t • eVec v j) := by rw [edge,edge,mix_eq,mix_eq,eVec,eVec]
theorem edge_cont {n} (v : Fin n→Pt) (i : Fin n) : Continuous (edge v i) := by
  unfold edge mix
  fun_prop
theorem cap_cont {n} (v : Fin n→Pt) (i j : Fin n) :
    Continuous (fun z : ℝ×ℝ=>cap2 v i j z.1 z.2) := by
  have E : (fun z : ℝ×ℝ=>cap2 v i j z.1 z.2) = fun z : ℝ×ℝ=>cap2 v i j 0 0 + pCoef (v i) (v j) (eVec v i)*z.1 + qCoef (v i) (v j) (eVec v j)*z.2 + zCoef (eVec v i) (eVec v j)*z.1*z.2 := funext (fun z=>cap_bilin v i j z.1 z.2)
  rw [E]
  fun_prop
theorem len_cont {n} (v : Fin n→Pt) (i j : Fin n) :
    Continuous (fun z : ℝ×ℝ=>lenSq (edge v i z.1) (edge v j z.2)) := by
  unfold lenSq
  have E := edge_cont v i
  have F := edge_cont v j
  fun_prop
def proper {n} (v : Fin n→Pt) : Prop := ∀ i, v i≠v (next i)
def admissible {n} (v : Fin n→Pt) (a : ℝ) (i j : Fin n) (s t : ℝ) : Prop :=
  i<j ∧ s∈Set.Icc 0 1 ∧ t∈Set.Icc 0 1 ∧ (cap2 v i j s t=a ∨ cap2 v i j s t=polygon2 v-a)
def pinned (s t : ℝ) : Prop := s=0 ∨ s=1 ∨ t=0 ∨ t=1
end GreedyCut
