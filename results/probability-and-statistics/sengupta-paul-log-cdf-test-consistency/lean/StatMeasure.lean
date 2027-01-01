import Base
import Weighted
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
open MeasureTheory Set Finset
namespace SP
noncomputable section

lemma sup'_meas {A B : Type*} [MeasurableSpace A] (s : Finset B) (hs : s.Nonempty)
    {f : B → A → ℝ} (hf : ∀ b∈s, Measurable (f b)) :
    Measurable (fun x => s.sup' hs (fun b => f b x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (by simpa using hs)
  | @insert b s hb ih =>
    by_cases h : s.Nonempty
    · have H := ih h fun a ha => hf a (mem_insert_of_mem ha)
      have F := hf b (mem_insert_self ..)
      convert F.max H using 1
      funext x
      exact Finset.sup'_insert h _
    · have h' : s=∅ := Finset.not_nonempty_iff_eq_empty.1 h
      subst s
      simpa using hf b (mem_insert_self b ∅)
lemma chord_meas {A : Type*} [MeasurableSpace A] {x y : ℕ → A → ℝ}
    (hx : ∀ j, Measurable (x j)) (hy : ∀ j, Measurable (y j)) (i j k : ℕ) :
    Measurable (fun a => chord (fun l => x l a) (fun l => y l a) i j k) := by
  let t (a : A) := (x j a-x i a)/(x k a-x i a)
  have ht : Measurable t := ((hx j).sub (hx i)).div ((hx k).sub (hx i))
  exact (((measurable_const.sub ht).mul (hy i)).add (ht.mul (hy k))).sub (hy j)
lemma stat_meas {A : Type*} [MeasurableSpace A] {x y : ℕ → A → ℝ}
    (hx : ∀ j, Measurable (x j)) (hy : ∀ j, Measurable (y j)) (n : ℕ) (w : ℕ→ℝ) :
    Measurable (fun a => stat n (fun j => x j a) (fun j => y j a) w) := by
  apply sup'_meas
  rintro ⟨i,j,k⟩ h
  by_cases H : 0 < i ∧ i < j ∧ j < k
  · have E : (fun a => val (fun l => x l a) (fun l => y l a) w (i,j,k)) = (fun a => w j*chord (fun l => x l a) (fun l => y l a) i j k) := by
      funext a; simp [val,H.1,H.2.1,H.2.2]
    rw [E]
    exact measurable_const.mul (chord_meas hx hy i j k)
  · simpa only [val,if_neg H] using (measurable_const : Measurable (fun _ : A => (0:ℝ)))

def rankR (n : ℕ) (x : ℕ→ℝ) (j : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 n, if x l ≤ x j then (1:ℝ) else 0
def ordY (n : ℕ) (x : ℕ→ℝ) (j : ℕ) := Real.log (rankR n x j / n)

lemma rank_meas {A : Type*} [MeasurableSpace A] {x : ℕ → A → ℝ}
    (hx : ∀ j, Measurable (x j)) (n j : ℕ) :
    Measurable (fun a => rankR n (fun l => x l a) j) := by
  unfold rankR
  apply Finset.measurable_sum
  intro l hl
  exact Measurable.ite (measurableSet_le (hx l) (hx j)) measurable_const measurable_const
lemma ord_meas {A : Type*} [MeasurableSpace A] {x : ℕ → A → ℝ}
    (hx : ∀ j, Measurable (x j)) (n j : ℕ) :
    Measurable (fun a => ordY n (fun l => x l a) j) :=
  Real.measurable_log.comp ((rank_meas hx n j).div_const _)

def valid (x : ℕ→ℝ) (p : ℕ×ℕ×ℕ) : Prop :=
  0 < p.1 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ x p.1 < x p.2.1 ∧ x p.2.1 < x p.2.2

instance (x : ℕ→ℝ) (p : ℕ×ℕ×ℕ) : Decidable (valid x p) := by
  unfold valid; infer_instance

def tiedVal (n : ℕ) (x w : ℕ → ℝ) (p : ℕ×ℕ×ℕ) : ℝ :=
  if valid x p then w p.2.1 * chord x (ordY n x) p.1 p.2.1 p.2.2 else 0
def test (n : ℕ) (x w : ℕ→ℝ) : ℝ := (T n).sup' (Tne n) (tiedVal n x w)
lemma test_nonneg (n : ℕ) (x w : ℕ→ℝ) : 0 ≤ test n x w := by
  have H := Finset.le_sup' (tiedVal n x w) ((Tmem n 0 0 0).2 (by simp))
  change 0 ≤ (T n).sup' (Tne n) _
  have E : tiedVal n x w (0,0,0) = 0 := by simp [tiedVal,valid]
  rw [← E]; exact H
lemma test_meas {A : Type*} [MeasurableSpace A] {x : ℕ → A → ℝ}
    (hx : ∀ j, Measurable (x j)) (n : ℕ) (w : ℕ→ℝ) :
    Measurable (fun a => test n (fun j => x j a) w) := by
  apply sup'_meas
  rintro ⟨i,j,k⟩ h
  by_cases H : 0 < i ∧ i < j ∧ j < k
  · have hm : MeasurableSet {a : A | x i a < x j a ∧ x j a < x k a} :=
      (measurableSet_lt (hx i) (hx j)).inter (measurableSet_lt (hx j) (hx k))
    have hg : Measurable (fun a => w j * chord (fun l => x l a) (fun l => ordY n (fun k => x k a) l) i j k) := measurable_const.mul (chord_meas hx (ord_meas hx n) i j k)
    have E : (fun a => tiedVal n (fun l => x l a) w (i,j,k)) = fun a => if a ∈ {a : A | x i a < x j a ∧ x j a < x k a} then w j * chord (fun l => x l a) (fun l => ordY n (fun k => x k a) l) i j k else 0 := by
      funext a; simp [tiedVal,valid,H.1,H.2.1,H.2.2]
    rw [E]; exact Measurable.ite hm hg measurable_const
  · have hg : (fun a : A => tiedVal n (fun l => x l a) w (i,j,k)) = fun _ => 0 := by
      funext a
      have hv : ¬ valid (fun l => x l a) (i,j,k) := fun h => H ⟨h.1,h.2.1,h.2.2.1⟩
      unfold tiedVal; exact if_neg hv
    rw [hg]; exact measurable_const

lemma rank_strict {n j : ℕ} {x : ℕ→ℝ}
    (hx : ∀ i j, 0 < i → i < j → j ≤ n → x i < x j) (hj : 0 < j) (hjn : j ≤ n) :
    rankR n x j = j := by
  classical
  unfold rankR
  have H : ∀ l ∈ Finset.Icc 1 n, (x l ≤ x j) ↔ l ≤ j := by
    intro l hl
    have hl' := Finset.mem_Icc.mp hl
    constructor
    · intro h
      by_contra! h'
      exact (not_le_of_gt (hx j l hj h' hl'.2)) h
    · intro h
      rcases h.eq_or_lt with rfl|h'
      · rfl
      · exact (hx l j (by omega) h' hjn).le
  calc (∑ l ∈ Finset.Icc 1 n, if x l ≤ x j then (1:ℝ) else 0) =
      ∑ l ∈ Finset.Icc 1 n, if l ≤ j then (1:ℝ) else 0 := sum_congr rfl fun l hl => by simp only [H l hl]
    _ = ∑ l ∈ (Finset.Icc 1 n).filter (fun l => l ≤ j), (1:ℝ) := (sum_filter ..).symm
    _ = j := by
      have E : (Finset.Icc 1 n).filter (fun l => l ≤ j) = Finset.Icc 1 j := by
        ext l; simp; omega
      rw [E, sum_const, Nat.card_Icc]
      simp

lemma test_strict {n : ℕ} (x w : ℕ→ℝ)
    (hx : ∀ i j, 0 < i → i < j → j ≤ n → x i < x j) :
    test n x w = stat n x logRank w := by
  unfold test stat
  apply Finset.sup'_congr (Tne n) rfl
  rintro ⟨i,j,k⟩ hp
  have Hk := ((Tmem n i j k).1 hp).2.2
  by_cases H : 0 < i ∧ i < j ∧ j < k
  · have hxi := hx i j H.1 H.2.1 (by omega)
    have hxj := hx j k (by omega) H.2.2 Hk
    have He : valid x (i,j,k) := ⟨H.1,H.2.1,H.2.2,hxi,hxj⟩
    rw [tiedVal,if_pos He,val,if_pos H]
    congr 1
    have E (l : ℕ) (hl : 0 < l) (hl' : l ≤ n) :
        ordY n x l = logRank l - Real.log n := by
      rw [ordY,rank_strict hx hl hl', Real.log_div (by exact_mod_cast (show l≠0 by omega)) (by exact_mod_cast (show n≠0 by omega))]
      rfl
    unfold chord
    rw [E i H.1 (by omega),E j (by omega) (by omega),E k (by omega) Hk]
    ring
  · have H' : ¬ valid x (i,j,k) := fun h => H ⟨h.1,h.2.1,h.2.2.1⟩
    simp [tiedVal,val,H,H']
lemma two_nodes (n : ℕ) (x w : ℕ→ℝ) {a b : ℝ}
    (h : ∀ i, 0 < i → i ≤ n → x i = a ∨ x i = b) : test n x w = 0 := by
  refine le_antisymm ?_ (test_nonneg ..)
  apply Finset.sup'_le
  rintro ⟨i,j,k⟩ hp
  unfold tiedVal
  split
  · rename_i H
    rcases H with ⟨hi,hij,hjk,hxi,hxj⟩
    have hk := ((Tmem n i j k).1 hp).2.2
    dsimp only at hi hij hjk hxi hxj
    rcases h i hi (by omega) with e|e <;> rcases h j (by omega) (by omega) with f|f <;>
      rcases h k (by omega) hk with g|g <;> rw [e,f] at hxi <;> rw [f,g] at hxj <;> linarith
  · rfl

end
end SP
