import GapEquiv
namespace SignedExtrema
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

theorem sum_if_eq_subtype {A R : Type*} [Fintype A] [AddCommMonoid R]
    (p : A → Prop) [DecidablePred p] (f : A → R) :
    (∑ a, if p a then f a else 0) = ∑ a : {a // p a}, f a.val := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
  · intro a ha
    simp [a.property]
  · intro a ha b hb h
    exact Subtype.ext h
  · intro b hb
    exact ⟨⟨b,(Finset.mem_filter.mp hb).2⟩,Finset.mem_univ _,rfl⟩
  · intro a ha
    rfl

theorem A_gap {R : Type*} [CommSemiring R] (S : Finset Pattern) (m n : ℕ) (q : R) :
    A S m n q = ∑ w : Word n, ∑ e : GapVec m n,
      if wordAvoids S w ∧ dcount w + gapSum e=m then q ^ (major w+gapWeight e) else 0 := by
  rw [A_exact,sum_if_eq_subtype]
  calc
    _ = ∑ p : {p : Word n × GapVec m n // wordAvoids S p.1 ∧ dcount p.1+gapSum p.2=m},
        q ^ (major p.val.1+gapWeight p.val.2) := by
      apply Fintype.sum_equiv (admissibleHistEquiv S m n)
      intro h
      rw [admissibleHist_weight S m n h]
    _ = ∑ p : Word n × GapVec m n,
      if wordAvoids S p.1 ∧ dcount p.1+gapSum p.2=m then
        q ^ (major p.1+gapWeight p.2) else 0 := (sum_if_eq_subtype (fun p : Word n × GapVec m n => wordAvoids S p.1 ∧ dcount p.1+gapSum p.2=m)
          (fun p => q ^ (major p.1+gapWeight p.2))).symm
    _ = _ := Fintype.sum_prod_type _

theorem gap_coord_le {m n : ℕ} (e : GapVec m n) (k : Fin (n+1)) :
    (e k).val ≤ gapSum e := by
  unfold gapSum
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (e i).val) (Finset.mem_univ k)

def liftGaps {m M n : ℕ} (hm : m≤M) (e : GapVec m n) : GapVec M n :=
  fun k => ⟨(e k).val,by have h := (e k).isLt; omega⟩

@[simp] theorem liftGaps_sum {m M n : ℕ} (hm : m≤M) (e : GapVec m n) :
    gapSum (liftGaps hm e) = gapSum e := rfl
@[simp] theorem liftGaps_weight {m M n : ℕ} (hm : m≤M) (e : GapVec m n) :
    gapWeight (liftGaps hm e) = gapWeight e := rfl

def restrictGaps {m M n : ℕ} (w : Word n) (e : GapVec M n)
    (hm : dcount w+gapSum e=m) : GapVec m n :=
  fun k => ⟨(e k).val,by have h := gap_coord_le e k; omega⟩

@[simp] theorem restrictGaps_sum {m M n : ℕ} (w : Word n) (e : GapVec M n)
    (hm : dcount w+gapSum e=m) : gapSum (restrictGaps w e hm) = gapSum e := rfl
@[simp] theorem restrictGaps_weight {m M n : ℕ} (w : Word n) (e : GapVec M n)
    (hm : dcount w+gapSum e=m) : gapWeight (restrictGaps w e hm) = gapWeight e := rfl

def cutoffEquiv {m M n : ℕ} (hm : m≤M) (w : Word n) :
    {e : GapVec m n // dcount w+gapSum e=m} ≃
    {e : GapVec M n // dcount w+gapSum e=m} where
  toFun e := ⟨liftGaps hm e.val,by simpa using e.property⟩
  invFun e := ⟨restrictGaps w e.val e.property,by simpa using e.property⟩
  left_inv e := by apply Subtype.ext; funext i; apply Fin.ext; rfl
  right_inv e := by apply Subtype.ext; funext i; apply Fin.ext; rfl

theorem A_gap_cutoff {R : Type*} [CommSemiring R] (S : Finset Pattern)
    {m M : ℕ} (hm : m≤M) (n : ℕ) (q : R) :
    A S m n q = ∑ w : Word n, ∑ e : GapVec M n,
      if wordAvoids S w ∧ dcount w+gapSum e=m then q ^ (major w+gapWeight e) else 0 := by
  rw [A_gap]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases ha : wordAvoids S w
  · simp only [ha,true_and]
    calc
      _ = ∑ e : {e : GapVec m n // dcount w+gapSum e=m},
          q^(major w+gapWeight e.val) :=
        sum_if_eq_subtype (fun e : GapVec m n => dcount w+gapSum e=m) (fun e => q^(major w+gapWeight e))
      _ = ∑ e : {e : GapVec M n // dcount w+gapSum e=m},
          q^(major w+gapWeight e.val) := by
        apply Fintype.sum_equiv (cutoffEquiv hm w)
        intro e
        rfl
      _ = _ := (sum_if_eq_subtype (fun e : GapVec M n => dcount w+gapSum e=m) (fun e => q^(major w+gapWeight e))).symm
  · simp [ha]

#print axioms A_gap_cutoff
end
end SignedExtrema
