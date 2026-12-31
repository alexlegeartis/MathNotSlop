import Word
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
open Finset
open scoped BigOperators
namespace StrausWilf

abbrev Table (n:ℕ) := Cell (Fin n) → Fin n
abbrev Triple (n:ℕ) := Fin 3 → Fin n
abbrev Motif (n:ℕ) := Fin 6 → Fin n

def assoc {n:ℕ} (f:Table n)(t:Triple n):Prop :=
  f (f (t 0,t 1),t 2)=f (t 0,f (t 1,t 2))
instance assocDecidable {n:ℕ} (f:Table n)(t:Triple n):Decidable (assoc f t) :=
  inferInstanceAs (Decidable (_ = _))

def realizes {n:ℕ} (f:Table n)(m:Motif n):Prop :=
  ∀ p:Fin 4,f (input (req m p))=output (req m p)
instance realizesDecidable {n:ℕ} (f:Table n)(m:Motif n):Decidable (realizes f m) :=
  inferInstanceAs (Decidable (∀ p:Fin 4,f (input (req m p))=output (req m p)))
def ind {n:ℕ} (m:Motif n)(f:Table n):ℝ := if realizes f m then 1 else 0
def X {n:ℕ} (f:Table n):ℝ := ((univ.filter (assoc f)).card:ℝ)

def prefix3 {n:ℕ}(m:Motif n):Triple n := fun i=>m (Fin.castLE (by decide:3≤6) i)
def fill {n:ℕ}(f:Table n)(t:Triple n):Motif n :=
  mk6 (t 0) (t 1) (t 2) (f (t 0,t 1)) (f (t 1,t 2)) (f (f (t 0,t 1),t 2))

lemma fill_prefix {n:ℕ}(f:Table n)(t:Triple n):prefix3 (fill f t)=t := by
  funext i; fin_cases i <;> rfl
lemma realizes_eq {n:ℕ}(f:Table n)(m:Motif n) :
    realizes f m ↔
    f (m 0,m 1)=m 3 ∧ f (m 1,m 2)=m 4 ∧
    f (m 3,m 2)=m 5 ∧ f (m 0,m 4)=m 5 := by
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2,h 3⟩
  · intro h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2

lemma realizes_fill {n:ℕ}(f:Table n)(t:Triple n) :
    realizes f (fill f t) ↔ assoc f t := by
  rw [realizes_eq]
  simp [fill,mk6,assoc,eq_comm]

lemma fill_unique {n:ℕ}(f:Table n)(m:Motif n)(h:realizes f m):
    fill f (prefix3 m)=m := by
  obtain ⟨h1,h2,h3,h4⟩:=realizes_eq f m |>.mp h
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact h1
  · exact h2
  · change f (f (m 0,m 1),m 2)=m 5
    rw [h1,h3]

/-- Every associative triple has exactly one successful six-label
motif. All possible collisions among labels are allowed. -/
theorem motif_expansion {n:ℕ} (f:Table n) :
    X f=∑ m:Motif n,ind m f := by
  have H : (univ.filter (assoc f)).card=(univ.filter (realizes f)).card := by
    apply card_bij (fun t _=>fill f t)
    · intro t ht
      exact mem_filter.mpr ⟨mem_univ _,(realizes_fill f t).mpr (mem_filter.mp ht).2⟩
    · intro t ht s hs he
      simpa only [fill_prefix] using congrArg prefix3 he
    · intro m hm
      have hreal:realizes f m:=(mem_filter.mp hm).2
      have hh:=fill_unique f m hreal
      refine ⟨prefix3 m,mem_filter.mpr ⟨mem_univ _,?_⟩,hh⟩
      apply (realizes_fill f _).mp
      rwa [hh]
  unfold X ind
  rw [H]
  simp [sum_filter,nsmul_eq_mul]

/-- Uniform expectation on the actual finite sample space of all tables. -/
def expect {Ω:Type*} [Fintype Ω] (Y:Ω→ℝ):ℝ :=
  (∑ ω,Y ω)/(Fintype.card Ω:ℝ)
def moment {Ω:Type*} [Fintype Ω] (Y:Ω→ℝ) (r:ℕ):ℝ :=
  expect (fun ω=>Y ω^r)
def mean {Ω:Type*} [Fintype Ω] (Y:Ω→ℝ):ℝ := expect Y
def variance {Ω:Type*} [Fintype Ω] (Y:Ω→ℝ):ℝ := expect (fun ω=>(Y ω-mean Y)^2)
def standardized {Ω:Type*} [Fintype Ω] (Y:Ω→ℝ) (ω:Ω):ℝ :=
  (Y ω-mean Y)/Real.sqrt (variance Y)
def cdf {Ω:Type*} [Fintype Ω] (Y:Ω→ℝ) (x:ℝ):ℝ :=
  expect (fun ω=>if Y ω≤x then 1 else 0)
lemma expect_zero {Ω:Type*} [Fintype Ω] : expect (fun _ : Ω=>0)=0 := by
  simp [expect]
lemma expect_congr {Ω:Type*} [Fintype Ω] {Y Z:Ω→ℝ} (h:∀ ω,Y ω=Z ω):
    expect Y=expect Z := by congr 1; funext ω; exact h ω

#print axioms motif_expansion
end StrausWilf
