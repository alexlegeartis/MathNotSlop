import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

/-! Finite rational expectations and the conditional stop-loss bound. -/
namespace Jordan
noncomputable section
open Finset
open scoped Classical

variable {X Y I : Type}

/-- Only finite laws are used. The interface avoids storing the sample history. -/
structure Law (X : Type) where
  ev : (X → ℚ) → ℚ
  mono : ∀ {f g : X → ℚ}, (∀ x, f x ≤ g x) → ev f ≤ ev g
  const : ∀ c, ev (fun _ => c) = c
  add : ∀ (f g : X → ℚ), ev (fun x => f x + g x) = ev f + ev g
  scale : ∀ (c : ℚ) (f : X → ℚ), ev (fun x => c * f x) = c * ev f

namespace Law
attribute [simp] const
def point (x : X) : Law X where
  ev f := f x
  mono h := h x
  const _ := rfl
  add _ _ := rfl
  scale _ _ := rfl

def weighted (s : Finset X) (p : X → ℚ) (hp : ∀ x ∈ s, 0 ≤ p x)
    (hs : ∑ x ∈ s, p x = 1) : Law X where
  ev f := ∑ x ∈ s, p x * f x
  mono h := sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x) (hp x hx)
  const c := by rw [← sum_mul, hs, one_mul]
  add _ _ := by simp only [mul_add, sum_add_distrib]
  scale c f := by rw [mul_sum]; exact sum_congr rfl fun i _ => mul_left_comm _ _ _

def bind (μ : Law X) (v : X → Law Y) : Law Y where
  ev f := μ.ev fun x => (v x).ev f
  mono h := μ.mono fun x => (v x).mono h
  const c := by simp
  add f g := by simp only [Law.add]
  scale c f := by simp only [Law.scale]

def map (μ : Law X) (g : X → Y) := μ.bind fun x => point (g x)

lemma sub (μ : Law X) (f g : X → ℚ) :
    μ.ev (fun x => f x - g x) = μ.ev f - μ.ev g := by
  simp only [sub_eq_add_neg, μ.add]
  have := μ.scale (-1) g
  simp only [neg_one_mul] at this
  rw [this]

lemma mul (μ : Law X) (f : X → ℚ) (c : ℚ) :
    μ.ev (fun x => f x * c) = μ.ev f * c := by
  simp only [mul_comm _ c, μ.scale]

lemma sum (μ : Law X) (s : Finset I) (f : X → I → ℚ) :
    μ.ev (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, μ.ev (fun x => f x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [sum_insert hi, μ.add, ih]

lemma nonneg (μ : Law X) {f : X → ℚ} (h : ∀ x, 0 ≤ f x) : 0 ≤ μ.ev f :=
  (μ.const 0).symm.le.trans (μ.mono h)

end Law

def hit (A : Prop) : ℚ := if A then 1 else 0

@[simp] lemma hit_yes {A : Prop} (h : A) : hit A = 1 := if_pos h
@[simp] lemma hit_no {A : Prop} (h : ¬A) : hit A = 0 := if_neg h
lemma hit_nn (A : Prop) : 0 ≤ hit A := by unfold hit; split <;> norm_num
lemma hit_le (A : Prop) : hit A ≤ 1 := by unfold hit; split <;> norm_num
lemma hit_and (A B : Prop) : hit (A ∧ B) = hit A * hit B := by
  by_cases h : A <;> simp [h]
lemma hit_mono {A B : Prop} (h : A → B) : hit A ≤ hit B := by
  by_cases a : A
  · rw [hit_yes a, hit_yes (h a)]
  · rw [hit_no a]; exact hit_nn _

def loss (t x : ℚ) := max (x - t) 0
lemma loss_mono (t : ℚ) {x y : ℚ} (h : x ≤ y) : loss t x ≤ loss t y :=
  max_le_max (sub_le_sub_right h _) le_rfl

private lemma increment {w x y t : ℚ} (hw : 0 ≤ w) (h : x ≤ y) :
    loss t (w+x) ≤ loss t x + (loss t (w+y) - loss t y) := by
  unfold loss
  simp only [max_def]
  split_ifs <;> linarith

/-- Conditional stop-loss comparison. Remove a largest exponent. On its nested
event all previous indicators are one, so its marginal increment is maximal. -/
theorem stopLoss (μ : Law X) (ν : Law ℕ) (A : I → X → Prop) (e : I → ℕ)
    (h : ∀ i, μ.ev (fun x => hit (A i x)) ≤ ν.ev (fun k => hit (e i ≤ k)))
    (w : I → ℚ) (hw : ∀ i, 0 ≤ w i) (t : ℚ) (s : Finset I) :
    μ.ev (fun x => loss t (∑ i ∈ s, w i * hit (A i x))) ≤
    ν.ev (fun k => loss t (∑ i ∈ s, w i * hit (e i ≤ k))) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨a, ha, hmax⟩ := s.exists_max_image e hs
    let r := s.erase a
    have ar : a ∉ r := notMem_erase _ _
    have hs' : insert a r = s := insert_erase ha
    have smaller := ih r (erase_ssubset ha)
    let b := ∑ i ∈ r, w i
    let d := loss t (w a + b) - loss t b
    have hd : 0 ≤ d := sub_nonneg.mpr (loss_mono _ (le_add_of_nonneg_left (hw a)))
    rw [← hs']
    simp only [sum_insert ar]
    calc
      _ ≤ μ.ev (fun x => loss t (∑ i ∈ r, w i * hit (A i x)) + d * hit (A a x)) := by
        apply μ.mono
        intro x
        by_cases H : A a x
        · rw [hit_yes H, mul_one, mul_one]
          exact increment (hw a) (sum_le_sum fun i _ => mul_le_of_le_one_right (hw i) (hit_le _))
        · simp [H]
      _ ≤ ν.ev (fun k => loss t (∑ i ∈ r, w i * hit (e i ≤ k)) + d * hit (e a ≤ k)) := by
        rw [μ.add, ν.add, μ.scale, ν.scale]
        exact add_le_add smaller (mul_le_mul_of_nonneg_left (h a) hd)
      _ ≤ _ := by
        apply ν.mono
        intro k
        by_cases H : e a ≤ k
        · have hb : (∑ i ∈ r, w i * hit (e i ≤ k)) = b := by
            apply sum_congr rfl
            intro i hi
            rw [hit_yes ((hmax i (mem_of_mem_erase hi)).trans H), mul_one]
          rw [hb, hit_yes H, mul_one, mul_one]
          unfold d; linarith
        · simp [H]
end
end Jordan
