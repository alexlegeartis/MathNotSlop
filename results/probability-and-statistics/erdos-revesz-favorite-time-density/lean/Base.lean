import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Data.Finset.Range
open scoped ENNReal
open Set MeasureTheory Finset
namespace ER
abbrev Path := ℕ → ℤ

def occ (f : Path) (n : ℕ) (x : ℤ) : ℕ :=
  ((Finset.range n).filter fun i => f i = x).card

lemma occ_zero (f : Path) (x : ℤ) : occ f 0 x = 0 := by simp [occ]

lemma occ_succ (f : Path) (n : ℕ) (x : ℤ) :
    occ f (n+1) x = occ f n x + (if f n = x then 1 else 0) := by
  classical
  have E : Finset.range (n+1) = insert n (Finset.range n) := by
    ext i; simp only [Finset.mem_range,Finset.mem_insert]; omega
  by_cases h : f n = x <;> simp [occ, E, Finset.filter_insert, h]

lemma occ_mono (f : Path) (x : ℤ) : Monotone (fun n => occ f n x) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [occ_succ]
  omega

lemma occ_pos_iff (f : Path) (n : ℕ) (x : ℤ) :
    0 < occ f n x ↔ ∃ i < n, f i = x := by
  simp [occ, Finset.card_pos, Finset.Nonempty, and_left_comm]

def height (f : Path) (n : ℕ) : ℕ :=
  (Finset.range n).sup (fun i => occ f n (f i))

lemma occ_le_height (f : Path) (n : ℕ) (x : ℤ) : occ f n x ≤ height f n := by
  by_cases h : 0 < occ f n x
  · obtain ⟨i,hi,he⟩ := (occ_pos_iff f n x).mp h
    rw [← he]
    exact Finset.le_sup (f := fun i => occ f n (f i)) (Finset.mem_range.mpr hi)
  · omega

lemma height_le (f : Path) (n h : ℕ) (hb : ∀ x, occ f n x ≤ h) :
    height f n ≤ h := Finset.sup_le fun i _ => hb (f i)

lemma height_pos (f : Path) {n : ℕ} (hn : 0 < n) :
    0 < height f n :=
  lt_of_lt_of_le ((occ_pos_iff f n (f 0)).2 ⟨0,hn,rfl⟩) (occ_le_height f n _)

lemma height_attain (f : Path) {n : ℕ} (hn : 0 < n) :
    ∃ x, occ f n x = height f n := by
  obtain ⟨i,hi,h⟩ := Finset.exists_max_image (Finset.range n) (fun i => occ f n (f i))
    ⟨0,Finset.mem_range.mpr hn⟩
  exact ⟨f i,le_antisymm (occ_le_height f n _) (Finset.sup_le h)⟩

lemma height_mono (f : Path) : Monotone (height f) := by
  intro n m h
  exact height_le f n _ fun x => (occ_mono f x h).trans (occ_le_height f m x)

def tie (f : Path) (n : ℕ) : Prop :=
  ∃ x y : ℤ, x ≠ y ∧ occ f n x = height f n ∧ occ f n y = height f n

def two (f : Path) (n : ℕ) (x : ℤ) (h : ℕ) : Prop :=
  occ f n x = h ∧ height f n = h ∧
    ∃ y : ℤ, y ≠ x ∧ occ f n y = h ∧ ∀ z : ℤ, occ f n z = h → z = x ∨ z = y

def enters (f : Path) (t h : ℕ) : Prop := two f (t+1) (f t) h

noncomputable def kappa (f : Path) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun t => tie f (t+1))).card

noncomputable def starts (f : Path) (N H : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun t => ∃ h ∈ Finset.Icc 1 H, enters f t h)).card

lemma kappa_le (f : Path) (N : ℕ) : kappa f N ≤ N := by
  classical
  unfold kappa
  exact Finset.card_filter_le _ _ |>.trans (by simp)

lemma kappa_mono (f : Path) : Monotone (kappa f) := by
  classical
  intro n m h
  exact Finset.card_le_card fun t ht => by
    simp only [kappa,Finset.mem_filter,Finset.mem_Icc] at ht ⊢
    exact ⟨⟨ht.1.1,ht.1.2.trans h⟩,ht.2⟩

lemma two_tie {f : Path} {n h : ℕ} {x : ℤ} (he : two f n x h) : tie f n := by
  obtain ⟨hx,hh,y,hy,hyh,_⟩ := he
  exact ⟨x,y,Ne.symm hy,hx.trans hh.symm,hyh.trans hh.symm⟩

lemma occ_meas (n : ℕ) (x : ℤ) : Measurable (fun f : Path => occ f n x) := by
  induction n with
  | zero => simp [occ_zero,measurable_const]
  | succ n ih =>
    simp_rw [occ_succ]
    exact ih.add (measurable_const.piecewise
      (measurableSet_eq_fun (measurable_pi_apply n) measurable_const) measurable_const)

lemma height_meas (n : ℕ) : Measurable (fun f : Path => height f n) := by
  classical
  have E (i : ℕ) : Measurable (fun f : Path => occ f n (f i)) :=
    measurable_to_countable' (fun h => by
      change MeasurableSet {f : Path | occ f n (f i) = h}
      have hh : {f : Path | occ f n (f i) = h} = ⋃ x : ℤ,
        {f : Path | f i = x} ∩ {f : Path | occ f n x = h} := by
        ext f; simp only [mem_setOf_eq, mem_iUnion,mem_inter_iff]
        constructor
        · intro H; exact ⟨f i,rfl,H⟩
        · rintro ⟨x,hx,H⟩; rw [hx]; exact H
      rw [hh]
      exact MeasurableSet.iUnion fun x =>
        (measurableSet_eq_fun (measurable_pi_apply i) (measurable_const (a := x))).inter
        (occ_meas n x (measurableSet_singleton h)))
  have H (s : Finset ℕ) :
      Measurable (fun f : Path => s.sup (fun i => occ f n (f i))) := by
    induction s using Finset.induction_on with
    | empty => simp [measurable_const]
    | insert i s hi ih =>
      simp only [Finset.sup_insert]
      exact (E i).sup ih
  exact H (Finset.range n)

lemma mExists {A : Type*} [Countable A] {P : A → Path → Prop}
    (h : ∀ a, MeasurableSet {f : Path | P a f}) :
    MeasurableSet {f : Path | ∃ a, P a f} := by
  simpa only [Set.setOf_exists] using MeasurableSet.iUnion h

lemma mAll {A : Type*} [Countable A] {P : A → Path → Prop}
    (h : ∀ a, MeasurableSet {f : Path | P a f}) :
    MeasurableSet {f : Path | ∀ a, P a f} := by
  simpa only [Set.setOf_forall] using MeasurableSet.iInter h

lemma mConst (p : Prop) : MeasurableSet {f : Path | p} := by
  by_cases H : p <;> simp [H]

lemma tie_meas (n : ℕ) : MeasurableSet {f : Path | tie f n} := by
  unfold tie
  apply mExists; intro x
  apply mExists; intro y
  exact (mConst (x ≠ y)).inter ((measurableSet_eq_fun
    (occ_meas n x) (height_meas n)).inter (measurableSet_eq_fun (occ_meas n y) (height_meas n)))

lemma two_meas (n h : ℕ) (x : ℤ) : MeasurableSet {f : Path | two f n x h} := by
  unfold two
  refine (measurableSet_eq_fun (occ_meas n x) measurable_const).inter
    ((measurableSet_eq_fun (height_meas n) measurable_const).inter ?_)
  apply mExists
  intro y
  refine (mConst (y ≠ x)).inter ((measurableSet_eq_fun (occ_meas n y) measurable_const).inter ?_)
  apply mAll; intro z
  by_cases H : z = x ∨ z = y
  · simpa [H] using (MeasurableSet.univ : MeasurableSet (Set.univ : Set Path))
  · simp only [H,imp_false]
    exact (measurableSet_eq_fun (occ_meas n z) (measurable_const (a := h))).compl

lemma enters_meas (t h : ℕ) : MeasurableSet {f : Path | enters f t h} := by
  have E : {f : Path | enters f t h} = ⋃ x : ℤ,
      {f : Path | f t = x} ∩ {f : Path | two f (t+1) x h} := by
    ext f; simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff]
    exact ⟨fun H => ⟨f t,rfl,H⟩,fun ⟨x,hx,H⟩ => by simpa [enters,hx] using H⟩
  rw [E]
  exact MeasurableSet.iUnion fun x =>
    (measurableSet_eq_fun (measurable_pi_apply t) measurable_const).inter (two_meas (t+1) h x)

end ER
