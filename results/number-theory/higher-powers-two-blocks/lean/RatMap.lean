import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

noncomputable section
open Set Polynomial
open scoped Polynomial
namespace HB

abbrev RF := RatFunc ℚ
abbrev Sphere := Option ℂ

def numC (f : RF) : ℂ[X] := f.num.map (algebraMap ℚ ℂ)
def denC (f : RF) : ℂ[X] := f.denom.map (algebraMap ℚ ℂ)
def dgr (f : RF) : ℕ := max f.num.natDegree f.denom.natDegree
def val (f : RF) (t : ℚ) : ℚ := RatFunc.eval (RingHom.id ℚ) t f
def sphereVal (f : RF) : Sphere → Sphere
  | none => if f.denom.natDegree<f.num.natDegree then none
      else some (if f.num.natDegree=f.denom.natDegree then (numC f).leadingCoeff/(denC f).leadingCoeff else 0)
  | some z => if (denC f).eval z=0 then none else some ((numC f).eval z/(denC f).eval z)

-- The local mapping degree, using finite root multiplicities or the
-- degree deficit of the homogeneous numerator at the infinity chart.
def localDeg (f : RF) (z : Sphere) : ℕ :=
  match z,sphereVal f z with
  | some t, none => (denC f).rootMultiplicity t
  | some t, some a => (numC f-Polynomial.C a * denC f).rootMultiplicity t
  | none, none => f.num.natDegree-f.denom.natDegree
  | none, some a => f.denom.natDegree-(numC f-Polynomial.C a * denC f).natDegree

def fiber (f : RF) (a : Sphere) : Set Sphere := {z | sphereVal f z=a}
def poles (f : RF) : Set Sphere := fiber f none
def marked (k : ℕ) : Finset Sphere :=
  insert none ((Finset.range k).image (fun a : ℕ=>some (a:ℂ)))
def preMark (f : RF) (k : ℕ) : Set Sphere := {z | sphereVal f z∈marked k}
def unionMark (f g : RF) (k l : ℕ) : Set Sphere := preMark f k ∪ preMark g l

def regular (f : RF) (t : ℚ) : Prop := f.denom.eval t≠0

def birational (f g : RF) : Prop := IntermediateField.adjoin ℚ ({f,g}:Set RF)=⊤

theorem marked_card (k : ℕ) : (marked k).card=k+1 := by
  unfold marked
  rw [Finset.card_insert_of_notMem]
  · rw [Finset.card_image_of_injective,Finset.card_range]
    intro a b h
    simpa using h
  · simp

theorem marked_none (k : ℕ) : (none:Sphere)∈marked k := Finset.mem_insert_self _ _

theorem marked_some {k : ℕ} {a : ℂ} : (some a : Sphere)∈marked k ↔ ∃ n : ℕ,n<k ∧ a=(n:ℂ) := by
  unfold marked
  simp only [Finset.mem_insert,Option.some_ne_none,false_or,Finset.mem_image,Finset.mem_range,Option.some.injEq]
  constructor <;> rintro ⟨n,hn,he⟩ <;> exact ⟨n,hn,he.symm⟩

theorem dgr_C (c : ℚ) : dgr (RatFunc.C c)=0 := by
  unfold dgr
  rw [RatFunc.num_C,RatFunc.denom_C]
  simp
theorem constant_of_dgr_zero {f : RF} (h : dgr f=0) : ∃ c : ℚ, f=RatFunc.C c := by
  apply (RatFunc.eq_C_iff f).mpr
  unfold dgr at h
  omega
theorem sphere_C (c : ℚ) (z : Sphere) : sphereVal (RatFunc.C c) z=some (c:ℂ) := by
  cases z <;> unfold sphereVal numC denC <;> rw [RatFunc.num_C,RatFunc.denom_C] <;> simp
theorem val_C (c t : ℚ) : val (RatFunc.C c) t=c := by
  unfold val
  rw [RatFunc.eval_C]
  rfl

theorem unmarked_constant {f : RF} (h : dgr f=0) {k U : ℕ} {t : ℚ} (hku : k≤U)
    (hv : val f t=U) : preMark f k=∅ := by
  obtain ⟨c,rfl⟩ := constant_of_dgr_zero h
  rw [val_C] at hv
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  change sphereVal (RatFunc.C c) z∈marked k at hz
  rw [sphere_C,marked_some] at hz
  obtain ⟨a,ha,he⟩ := hz
  have eq : (c:ℂ)=(U:ℂ) := by exact_mod_cast hv
  rw [eq] at he
  have he' : U=a := by exact_mod_cast he
  omega

theorem regular_of_val_nonzero {f : RF} {t : ℚ} (h : val f t≠0) : regular f t := by
  exact RatFunc.eval₂_denom_ne_zero h

theorem max_val_eq {f : RF} {t : ℚ} (h : regular f t) :
    sphereVal f (some (t:ℂ))=some ((val f t):ℂ) := by
  have he : (denC f).eval (t:ℂ)=((f.denom.eval t:ℚ):ℂ) := by
    rw [denC,Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply _ _
  have hn : (numC f).eval (t:ℂ)=((f.num.eval t:ℚ):ℂ) := by
    rw [numC,Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply _ _
  have h' : (denC f).eval (t:ℂ)≠0 := by rw [he]; exact_mod_cast h
  change (if (denC f).eval (t:ℂ)=0 then none else some ((numC f).eval (t:ℂ)/(denC f).eval (t:ℂ))) = some ((val f t):ℂ)
  rw [if_neg h',he,hn]
  simp [val,RatFunc.eval]
end HB
