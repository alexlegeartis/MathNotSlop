import Disjoint
import MeasureLaw
import Mathlib.Algebra.BigOperators.Fin
namespace Joag
open Finset MeasureTheory ProbabilityTheory
noncomputable section
/-- Upper-tail definition of positive quadrant dependence (strict thresholds,
    for all real threshold pairs as in Joag-Dev–Shepp–Vitale p125). -/
def PQD (ν : Measure Ω) (U V : Ω → ℝ) : Prop :=
  ∀ s t : ℝ, ν.real {x | s < U x} * ν.real {x | t < V x} ≤
       ν.real {x | s < U x ∧ t < V x}
def lin {n : ℕ} (Y : Fin n → Ω → ℝ) (a : Fin n → ℝ) (x : Ω) : ℝ :=
  ∑ i, a i * Y i x
/-- Nonnegative linear combinations with disjoint supports. This is equivalent
    to the complementary-coordinate partition definition (zero coefficients
    are allowed in either block). -/
def DPLD {n : ℕ} (ν : Measure Ω) (Y : Fin n → Ω → ℝ) : Prop :=
  ∀ a b : Fin n → ℝ, (∀ i, 0≤a i) → (∀ i, 0≤b i) →
    (∀ i, a i=0 ∨ b i=0) → PQD ν (lin Y a) (lin Y b)
def PLD {n : ℕ} (ν : Measure Ω) (Y : Fin n → Ω → ℝ) : Prop :=
  ∀ a b : Fin n → ℝ, (∀ i, 0≤a i) → (∀ i, 0≤b i) →
    PQD ν (lin Y a) (lin Y b)
def partitionDPLD {n : ℕ} (ν : Measure Ω) (Y : Fin n → Ω → ℝ) : Prop :=
  ∀ (A : Finset (Fin n)) (a b : Fin n → ℝ), (∀ i, 0≤a i) → (∀ i, 0≤b i) →
    PQD ν (fun x => ∑ i ∈ A, a i*Y i x) (fun x => ∑ i ∈ Aᶜ, b i*Y i x)
theorem partition_iff {n : ℕ} (ν : Measure Ω) (Y : Fin n→Ω→ℝ) :
    DPLD ν Y ↔ partitionDPLD ν Y := by
  classical
  constructor
  · intro h A a b ha hb
    let a' : Fin n→ℝ := fun i=>if i∈A then a i else 0
    let b' : Fin n→ℝ := fun i=>if i∈Aᶜ then b i else 0
    have ha' : ∀ i, 0 ≤ a' i := by intro i; unfold a'; split_ifs; exact ha i; positivity
    have hb' : ∀ i, 0 ≤ b' i := by intro i; unfold b'; split_ifs; exact hb i; positivity
    have hd : ∀ i, a' i=0 ∨ b' i=0 := by
      intro i
      by_cases hi:i∈A <;> simp [a',b',hi]
    have H := h a' b' ha' hb' hd
    have E1 : lin Y a' = fun x=>∑ i∈A,a i*Y i x := by
      funext x
      simp only [lin,a',ite_mul,zero_mul,←Finset.sum_filter]
      congr 1
      ext i
      simp
    have E2 : lin Y b' = fun x=>∑ i∈Aᶜ,b i*Y i x := by
      funext x
      simp only [lin,b',ite_mul,zero_mul,←Finset.sum_filter]
      congr 1
      ext i
      simp
    simpa only [E1,E2] using H
  · intro h a b ha hb hd
    let A : Finset (Fin n) := univ.filter (fun i=>a i≠0)
    have E1 : lin Y a = fun x=>∑ i∈A,a i*Y i x := by
      funext x
      unfold lin
      symm
      apply Finset.sum_subset (Finset.subset_univ A)
      intro i _ hi
      have hh : a i=0 := by simpa [A] using hi
      simp [hh]
    have E2 : lin Y b = fun x=>∑ i∈Aᶜ,b i*Y i x := by
      funext x
      unfold lin
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hh : a i ≠ 0 := by simpa [A] using hi
      have hh' : b i=0 := (hd i).resolve_left hh
      simp [hh']
    rw [E1,E2]
    exact h A a b ha hb
lemma lin_mono (a : Fin 4 → ℝ) (ha : ∀ i, 0 ≤ a i) : Monotone (lin X a) := by
  intro x y h
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (X_mono i h) (ha i))
lemma lin_dep (s : Finset (Fin 4)) (a : Fin 4 → ℝ) (ha : ∀ i, i∉s → a i=0) :
    Depends s (lin X a) := by
  intro x y h
  unfold lin
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi:i∈s
  · rw [X,X,h i hi]
  · simp [ha i hi]
def threshold (f : Ω → ℝ) (u : ℝ) : Ω→Bool :=
  fun x => decide (u < f x)
lemma threshold_mono {f : Ω→ℝ} (hf : Monotone f) (u : ℝ) : Monotone (ind (threshold f u)) := by
  intro x y h
  have H := hf h
  by_cases hx:u<f x
  · have hy : u<f y := hx.trans_le H
    simp [ind,threshold,bit,hx,hy]
  · simp [ind,threshold,bit,hx]
    split_ifs <;> norm_num
lemma threshold_dep (s : Finset (Fin 4)) {f : Ω → ℝ} (h : Depends s f) (u : ℝ) :
    Depends s (ind (threshold f u)) := by
  intro x y hx
  simp only [ind,threshold,h x y hx]
lemma threshold_event (f : Ω→ℝ) (u : ℝ) :
    {x | threshold f u x = true} = {x | u<f x} := by
  ext x
  simp [threshold]
/-- Positive quadrant dependence of real monotone functions of disjoint blocks. -/
theorem disjoint_pqd {s t : Finset (Fin 4)} {f g : Ω→ℝ}
    (h : Disjoint s t) (hf : Monotone f) (hg : Monotone g)
    (df : Depends s f) (dg : Depends t g) : PQD P f g := by
  intro u v
  let E := threshold f u
  let F := threshold g v
  have he : {x | E x = true} = {x | u<f x} := threshold_event f u
  have hg' : {x | F x = true} = {x | v<g x} := threshold_event g v
  have hboth : {x | (E x && F x) = true} = {x | u<f x ∧ v<g x} := by
    ext x
    simp [E,F,threshold]
  rw [←he,←hg',←hboth,event_prob,event_prob,event_prob]
  have H := disjoint_cov s t h (threshold_mono hf u) (threshold_mono hg v)
    (threshold_dep s df u) (threshold_dep t dg v)
  change 0 ≤ C (ind E) (ind F) at H
  rw [C_ind] at H
  nlinarith
theorem dpld : DPLD P X := by
  intro a b ha hb hd
  classical
  let s : Finset (Fin 4) := univ.filter (fun i=>a i≠0)
  let t : Finset (Fin 4) := univ.filter (fun i=>b i≠0)
  have h : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have ha' : a i≠0 := by simpa [s] using hi
    have hb' : b i≠0 := by simpa [t] using hj
    exact hb' ((hd i).resolve_left ha')
  have da : Depends s (lin X a) := lin_dep s a (by intro i hi; simpa [s] using hi)
  have db : Depends t (lin X b) := lin_dep t b (by intro i hi; simpa [t] using hi)
  exact disjoint_pqd h (lin_mono a ha) (lin_mono b hb) da db
theorem actual_disjoint_cov {s t : Finset (Fin 4)} {f g : Ω→ℝ}
    (h : Disjoint s t) (hf : Monotone f) (hg : Monotone g)
    (df : Depends s f) (dg : Depends t g) : 0 ≤ covariance f g P := by
  rw [actual_cov]
  exact div_nonneg (disjoint_cov s t h hf hg df dg) (by norm_num)
/-- Literal functions on the selected coordinate blocks, with no restrictions
    on the values of the increasing real functions. -/
theorem coordinate_block_cov (s t : Finset (Fin 4))
    (h : Disjoint s t)
    (F : (s → Bool) → ℝ) (G : (t → Bool) → ℝ)
    (hF : Monotone F) (hG : Monotone G) :
    0 ≤ covariance (fun x : Ω => F (fun i => x i.val))
      (fun x : Ω => G (fun i => x i.val)) P := by
  apply actual_disjoint_cov h
  · intro x y hxy
    exact hF (fun i => hxy i.val)
  · intro x y hxy
    exact hG (fun i => hxy i.val)
  · intro x y hxy
    exact congrArg F (funext fun i => hxy i.val i.property)
  · intro x y hxy
    exact congrArg G (funext fun i => hxy i.val i.property)
end
end Joag
