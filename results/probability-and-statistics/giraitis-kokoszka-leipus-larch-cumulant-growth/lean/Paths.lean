import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace Larch
noncomputable section
open scoped BigOperators
open Finset
/-- The nonnegative index j represents the strictly positive lag j+1. -/
def pathFinset (K m : ℕ) : Finset (List ℕ) :=
  (univ : Finset (Fin m→Fin K)).image (fun f=>List.ofFn (fun j=>(f j).val))
def paths (K : ℕ) : Finset (List ℕ) := (range (K+1)).biUnion (pathFinset K)
lemma pathFinset_iff (K m : ℕ) (p : List ℕ) :
    p∈pathFinset K m ↔ p.length=m ∧ ∀ j∈p,j<K := by
  constructor
  · intro hp
    obtain ⟨f,_,rfl⟩ := mem_image.mp hp
    refine ⟨by simp,?_⟩
    intro j hj
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hj
    exact (f a).isLt
  · rintro ⟨hm,hp⟩
    subst m
    let f : Fin p.length→Fin K := fun j=>⟨p.get j,hp _ (List.get_mem p j)⟩
    exact mem_image.mpr ⟨f,mem_univ _,List.ofFn_get _⟩
lemma paths_iff (K : ℕ) (p : List ℕ) : p∈paths K ↔ p.length≤K ∧ ∀ j∈p,j<K := by
  simp only [paths,mem_biUnion,mem_range,pathFinset_iff]
  constructor
  · rintro ⟨m,hm,hl,hp⟩
    exact ⟨by omega,hp⟩
  · rintro ⟨h,hp⟩
    exact ⟨p.length,by omega,rfl,hp⟩
lemma paths_mono {K L : ℕ} (h : K≤L) : paths K⊆paths L := by
  intro p hp
  obtain ⟨h1,h2⟩ := (paths_iff K p).mp hp
  exact (paths_iff L p).mpr ⟨h1.trans h,fun j hj=>(h2 j hj).trans_le h⟩

abbrev Path (K : ℕ) := {p : List ℕ // p∈paths K}
abbrev SqPath (K : ℕ) := Path K × Path K
def mkPath (K : ℕ) (p : List ℕ) (hl : p.length≤K) (h : ∀ j∈p,j<K) : Path K :=
  ⟨p,(paths_iff K p).mpr ⟨hl,h⟩⟩
def emptyPath (K : ℕ) : Path K := mkPath K [] (by simp) (by simp)
def onePath (K j : ℕ) (hK : 1≤K) (hj : j<K) : Path K :=
  mkPath K [j] (by simpa) (by simpa)
def twoPath (K i j : ℕ) (hK : 2≤K) (hi : i<K) (hj : j<K) : Path K :=
  mkPath K [i,j] (by simpa) (by simp [hi,hj])

/-- Ordered decreasing list of innovation times, including the current innovation. -/
def tailTimes : ℤ → List ℕ → List ℤ
  | _, [] => []
  | t, j::js => (t-(j:ℤ)-1)::tailTimes (t-(j:ℤ)-1) js
def times (t : ℤ) (p : List ℕ) : List ℤ := t::tailTimes t p
def weight (b : ℕ→ℝ) (p : List ℕ) : ℝ := (p.map b).prod
def monomial (x : ℤ→ℝ) (L : List ℤ) : ℝ := (L.map x).prod
lemma mono_append (x : ℤ→ℝ) (L M : List ℤ) :
    monomial x (L++M)=monomial x L*monomial x M := by simp [monomial,List.map_append,List.prod_append]
def returnTrunc (b : ℕ→ℝ) (K : ℕ) (t : ℤ) (x : ℤ→ℝ) : ℝ :=
  ∑ p : Path K, weight b p.1 * monomial x (times t p.1)
def sqWeight (b : ℕ→ℝ) {K : ℕ} (p : SqPath K) : ℝ := weight b p.1.1 * weight b p.2.1
/-- Reorder only the two factor-lists when needed, to put the shorter path first.
The two ordered path choices remain distinct in the polynomial index. -/
def sqTimes {K : ℕ} (t : ℤ) (p : SqPath K) : List ℤ :=
  if p.1.1.length≤p.2.1.length then times t p.1.1 ++ times t p.2.1
  else times t p.2.1 ++ times t p.1.1
lemma squareExpansion (b : ℕ→ℝ) (K : ℕ) (t : ℤ) (x : ℤ→ℝ) :
    (returnTrunc b K t x)^2 =
      ∑ p : SqPath K, sqWeight b p * monomial x (sqTimes t p) := by
  rw [pow_two,returnTrunc,Finset.sum_mul,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [sqWeight,sqTimes]
  split_ifs <;> rw [mono_append] <;> ring
lemma weight_nonneg (b : ℕ→ℝ) (hb : ∀ j,0≤b j) (p : List ℕ) : 0≤weight b p := by
  unfold weight
  induction p with
  | nil => simp
  | cons j js ih => simpa using mul_nonneg (hb j) ih
lemma sqWeight_nonneg (b : ℕ→ℝ) (hb : ∀ j,0≤b j) {K : ℕ} (p : SqPath K) :
    0≤sqWeight b p := mul_nonneg (weight_nonneg b hb _) (weight_nonneg b hb _)
end
end Larch
#print axioms Larch.squareExpansion
