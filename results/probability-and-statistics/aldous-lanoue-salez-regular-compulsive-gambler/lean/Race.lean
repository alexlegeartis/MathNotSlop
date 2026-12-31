import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic

open Finset
open scoped BigOperators
namespace ALS

/-- A finite probability distribution. The actual clock order is a finite
random permutation, so no continuous-time measure formalization is needed. -/
structure Law (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ w ω
  total : ∑ ω, w ω = 1

variable {Ω : Type*} [Fintype Ω]

noncomputable def expectation (d : Law Ω) (f : Ω→ℝ) : ℝ := ∑ ω, d.w ω*f ω

noncomputable def ind (p : Prop) : ℝ := by classical exact if p then 1 else 0
noncomputable def prob (d : Law Ω) (P : Ω→Prop) : ℝ := expectation d (fun ω=>ind (P ω))

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by classical unfold ind; split <;> norm_num

theorem ind_true {p : Prop} (hp : p) : ind p=1 := by classical simp [ind,hp]
theorem ind_false {p : Prop} (hp : ¬p) : ind p=0 := by classical simp [ind,hp]

theorem ind_mono {p q : Prop} (h : p→q) : ind p ≤ ind q := by
  classical
  by_cases hp : p
  · rw [ind_true hp,ind_true (h hp)]
  · rw [ind_false hp]; exact ind_nonneg q

theorem exp_mono (d : Law Ω) {f g : Ω→ℝ} (h : ∀ ω, f ω≤g ω) :
    expectation d f≤expectation d g := by
  unfold expectation
  exact sum_le_sum (fun ω _=>mul_le_mul_of_nonneg_left (h ω) (d.nonneg ω))

theorem exp_add (d : Law Ω) (f g : Ω→ℝ) :
    expectation d (fun ω=>f ω+g ω)=expectation d f+expectation d g := by
  simp [expectation,mul_add,sum_add_distrib]

theorem exp_sub (d : Law Ω) (f g : Ω→ℝ) :
    expectation d (fun ω=>f ω-g ω)=expectation d f-expectation d g := by
  simp [expectation,mul_sub,sum_sub_distrib]

theorem exp_const (d : Law Ω) (a : ℝ) :
    expectation d (fun _=>a)=a := by rw [expectation,← Finset.sum_mul,d.total,one_mul]

theorem exp_mul (d : Law Ω) (a : ℝ) (f : Ω→ℝ) :
    expectation d (fun ω=>a*f ω)=a*expectation d f := by
  unfold expectation
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro ω hω; ring

theorem exp_sum {I : Type*} (d : Law Ω) (S : Finset I) (f : I→Ω→ℝ) :
    expectation d (fun ω=>∑ i∈S,f i ω)=∑ i∈S,expectation d (f i) := by
  simp only [expectation,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem prob_congr (d : Law Ω) {P Q : Ω→Prop} (h : ∀ ω,P ω↔Q ω) : prob d P=prob d Q := by
  unfold prob
  congr 1
  funext ω
  rw [propext (h ω)]

theorem prob_diff (d : Law Ω) {P Q : Ω→Prop} (h : ∀ ω,Q ω→P ω) :
    prob d (fun ω=>P ω∧¬Q ω)=prob d P-prob d Q := by
  classical
  rw [prob,prob,prob,←exp_sub]
  congr 1
  funext ω
  by_cases hP : P ω <;> by_cases hQ : Q ω <;> simp_all [ind]

theorem prob_nonneg (d : Law Ω) (P : Ω→Prop) : 0≤prob d P := by
  unfold prob expectation
  exact sum_nonneg (fun ω _=>mul_nonneg (d.nonneg ω) (ind_nonneg _))

/-- The earliest clock in the union of killers and blockers belongs to
the killers, expressed without choosing its index. -/
def race {E : Type*} (t : E→ℕ) (K B : Finset E) : Prop :=
  ∃ k∈K, ∀ b∈B, t k<t b

theorem race_mono {E : Type*} {t : E→ℕ} {K K' B : Finset E} (h : K⊆K') :
    race t K B → race t K' B := by rintro ⟨k,hk,hb⟩; exact ⟨k,h hk,hb⟩

theorem race_union {E : Type*} [DecidableEq E] (t : E→ℕ) (K B C : Finset E) :
    race t K (B∪C) ↔ race t K B ∧ race t K C := by
  constructor
  · rintro ⟨k,hk,h⟩
    exact ⟨⟨k,hk,fun b hb=>h b (mem_union.mpr (Or.inl hb))⟩,
      ⟨k,hk,fun c hc=>h c (mem_union.mpr (Or.inr hc))⟩⟩
  · rintro ⟨⟨k,hk,hB⟩,⟨l,hl,hC⟩⟩
    by_cases h : t k≤t l
    · exact ⟨k,hk,fun b hb=>(mem_union.mp hb).elim (hB b) (fun hc=>h.trans_lt (hC b hc))⟩
    · exact ⟨l,hl,fun b hb=>(mem_union.mp hb).elim (fun hb=> (le_of_not_ge h).trans_lt (hB b hb)) (hC b)⟩

/-- Primitive independent-clock race law: for disjoint groups of distinct
edge labels, each group's winning subfamily is hit with its cardinal
fraction. This is the standard exchangeability/independence conclusion
for iid continuous first clocks (Aldous–Lanoue–Salez v1 §3.1 p14).
No gambler-specific event calculation is included. -/
def IndependentRaces {E : Type*} [DecidableEq E] (d : Law Ω) (t : Ω→E→ℕ) : Prop :=
  ∀ (I : Type) (S : Finset I) (K B : I→Finset E),
    (∀ i∈S, (K i).Nonempty ∧ Disjoint (K i) (B i)) →
    (∀ i∈S, ∀ j∈S, i≠j → Disjoint (K i∪B i) (K j∪B j)) →
    prob d (fun ω=>∀ i∈S, race (t ω) (K i) (B i)) =
      ∏ i∈S, ((K i).card:ℝ)/((K i).card+(B i).card:ℝ)

end ALS
