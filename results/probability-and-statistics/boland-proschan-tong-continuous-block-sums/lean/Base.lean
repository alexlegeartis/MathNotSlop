import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped BigOperators
noncomputable section
namespace BlockSums
abbrev V (n : ℕ) := Fin n → ℝ

/-- Sums of the k largest entries are the maxima among all k-element
subsets. Thus this definition is precisely ordinary majorization. -/
def Majorizes {n : ℕ} (x y : V n) : Prop :=
  (∑ i, x i) = ∑ i, y i ∧
  ∀ s : Finset (Fin n), ∃ t : Finset (Fin n),
    t.card = s.card ∧ (∑ i ∈ s, y i) ≤ ∑ i ∈ t, x i

def SchurConcave {n : ℕ} (f : V n → ℝ) : Prop :=
  ∀ x y, Majorizes x y → f x ≤ f y

def mean (x : V 4) : ℝ := (∑ i, x i)/4
def lower (x : V 4) : Prop := ∀ i, -1 ≤ x i - mean x
def upper (x : V 4) : Prop := ∀ i, x i - mean x ≤ 1

def D : Set (V 4) := {x | |mean x| ≤ 1 ∧ (lower x ∨ upper x)}

noncomputable def f (x : V 4) : ℝ := by classical exact if x ∈ D then 1/128 else 0

theorem mean_eq {x y : V 4} (h : Majorizes x y) : mean x = mean y := by
  unfold mean
  rw [h.1]

theorem upper_coord {n : ℕ} {x y : V n} (h : Majorizes x y) (b : ℝ)
    (hx : ∀ i, x i ≤ b) : ∀ i, y i ≤ b := by
  intro i
  obtain ⟨t,ht,hs⟩ := h.2 {i}
  have ht' : t.card = 1 := by simpa using ht
  obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp ht'
  simp only [Finset.sum_singleton] at hs
  exact hs.trans (hx j)

theorem lower_coord {n : ℕ} {x y : V n} (h : Majorizes x y) (b : ℝ)
    (hx : ∀ i, b ≤ x i) : ∀ i, b ≤ y i := by
  classical
  intro i
  let s : Finset (Fin n) := Finset.univ.erase i
  obtain ⟨t,ht,hs⟩ := h.2 s
  have hc : tᶜ.card = 1 := by
    rw [Finset.card_compl,ht]
    simp [s]
    have := i.isLt
    omega
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hc
  have hxs : (∑ k ∈ t, x k) + x j = ∑ k, x k := by
    have H := Finset.sum_add_sum_compl t x
    rwa [hj,Finset.sum_singleton] at H
  have hys : (∑ k ∈ s, y k) + y i = ∑ k, y k := by
    simp [s]
  linarith [h.1,hx j]

theorem D_down {x y : V 4} (h : Majorizes x y) (hx : x∈D) : y∈D := by
  obtain ⟨hc,hl|hu⟩ := hx
  · constructor
    · rwa [← mean_eq h]
    · left
      have H := lower_coord h (mean x-1) (fun i => by have := hl i; linarith)
      intro i
      rw [← mean_eq h]
      linarith [H i]
  · constructor
    · rwa [← mean_eq h]
    · right
      have H := upper_coord h (mean x+1) (fun i => by have := hu i; linarith)
      intro i
      rw [← mean_eq h]
      linarith [H i]

theorem f_nonneg (x : V 4) : 0 ≤ f x := by
  classical
  unfold f
  split <;> norm_num

theorem f_schur : SchurConcave f := by
  classical
  intro x y h
  by_cases hx : x∈D
  · have hy := D_down h hx
    simp [f,hx,hy]
  · simpa [f,hx] using f_nonneg y

def block (x : V 4) : V 2 := ![x 0+x 1,x 2+x 3]
def c (y : V 2) : ℝ := (y 0+y 1)/4
def a (y : V 2) : ℝ := (y 0-y 1)/4
def coord (y u : V 2) : V 4 :=
  ![y 0/2+u 0,y 0/2-u 0,y 1/2+u 1,y 1/2-u 1]

theorem coord_block (y u : V 2) : block (coord y u) = y := by
  ext i
  fin_cases i <;> simp [block,coord]

theorem coord_mean (y u : V 2) : mean (coord y u) = c y := by
  simp [mean,c,coord,Fin.sum_univ_succ]
  ring

theorem coord_lower (y u : V 2) :
    lower (coord y u) ↔ |u 0| ≤ 1+a y ∧ |u 1| ≤ 1-a y := by
  rw [lower,coord_mean]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp [coord,c] at h0 h1 h2 h3
    simp [abs_le,a]
    constructor <;> constructor <;> linarith
  · rintro ⟨hu,hv⟩ i
    rw [abs_le] at hu hv
    fin_cases i <;> simp [coord,a,c] at * <;> linarith [hu.1,hu.2,hv.1,hv.2]

theorem coord_upper (y u : V 2) :
    upper (coord y u) ↔ |u 0| ≤ 1-a y ∧ |u 1| ≤ 1+a y := by
  rw [upper,coord_mean]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp [coord,c] at h0 h1 h2 h3
    simp [abs_le,a]
    constructor <;> constructor <;> linarith
  · rintro ⟨hu,hv⟩ i
    rw [abs_le] at hu hv
    fin_cases i <;> simp [coord,a,c] at * <;> linarith [hu.1,hu.2,hv.1,hv.2]

theorem coord_mem (y u : V 2) :
    coord y u ∈ D ↔ |c y| ≤ 1 ∧
      ((|u 0| ≤ 1+a y ∧ |u 1| ≤ 1-a y) ∨
       (|u 0| ≤ 1-a y ∧ |u 1| ≤ 1+a y)) := by
  change _ ∧ _ ↔ _
  rw [coord_mean,coord_lower,coord_upper]

def area (t : ℝ) : ℝ := 4*(1+2*|t|-3*t^2)
noncomputable def g (y : V 2) : ℝ := by
  classical exact if |c y|≤1 ∧ |a y|≤1 then area (a y)/128 else 0

theorem area_nonneg {t : ℝ} (h : |t|≤1) : 0≤area t := by
  unfold area
  have hab := abs_nonneg t
  have hs : |t|^2=t^2 := sq_abs t
  have hprod := mul_nonneg (sub_nonneg.mpr h) (show 0≤1+3*|t| by linarith)
  nlinarith

theorem g_nonneg (y : V 2) : 0≤g y := by
  classical
  unfold g
  split
  next h => exact div_nonneg (area_nonneg h.2) (by norm_num)
  next => rfl

def T (y : V 2) : V 2 := ![(3*y 0+y 1)/4,(y 0+3*y 1)/4]
theorem c_T (y : V 2) : c (T y)=c y := by simp [c,T]; ring
theorem a_T (y : V 2) : a (T y)=a y/2 := by simp [a,T]; ring

theorem majorizes_T (y : V 2) : Majorizes y (T y) := by
  classical
  constructor
  · simp [T,Fin.sum_univ_two]; ring
  · intro s
    have hcard : s.card ≤ 2 := by simpa using Finset.card_le_univ s
    have hc : s.card=0 ∨ s.card=1 ∨ s.card=2 := by omega
    rcases hc with h0|h1|h2
    · have h := Finset.card_eq_zero.mp h0
      subst s
      exact ⟨∅,rfl,by simp⟩
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h1
      by_cases h : y 0 ≤ y 1
      · refine ⟨{1},by simp,?_⟩
        simp only [Finset.sum_singleton]
        fin_cases i <;> simp [T] <;> linarith
      · refine ⟨{0},by simp,?_⟩
        simp only [Finset.sum_singleton]
        fin_cases i <;> simp [T] <;> linarith
    · have hs : s=Finset.univ := Finset.eq_univ_of_card s (by simpa using h2)
      subst s
      refine ⟨Finset.univ,rfl,?_⟩
      simp [T,Fin.sum_univ_two]
      linarith

def p : V 2 := ![2/3,-2/3]
def q : V 2 := ![1/3,-1/3]
theorem T_p : T p=q := by ext i; fin_cases i <;> norm_num [T,p,q]
theorem gp : g p=1/24 := by norm_num [g,p,c,a,area,abs_of_nonneg]
theorem gq : g q=5/128 := by norm_num [g,q,c,a,area,abs_of_nonneg]
theorem gap : g q<g p := by rw [gp,gq]; norm_num
theorem gap_value : g p-g q=1/384 := by rw [gp,gq]; norm_num

theorem g_not_schur : ¬ SchurConcave g := by
  intro H
  have h := H p (T p) (majorizes_T p)
  rw [T_p] at h
  exact not_lt_of_ge h gap
end BlockSums
