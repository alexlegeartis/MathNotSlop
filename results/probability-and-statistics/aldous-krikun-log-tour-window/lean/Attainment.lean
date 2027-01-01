import Route
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat
open Set
namespace AK
noncomputable section
variable {X : Type*} [MetricSpace X] {S : Set X}

lemma good_finite (hs : S.Finite) (m : ℕ) : {w | GoodList S m w}.Finite := by
  letI := hs.fintype
  let F : (Fin m → ↥S) → List X := fun f => List.ofFn (fun i => (f i).val)
  apply (Set.finite_range F).subset
  intro w hw
  obtain ⟨hl,_,hmem⟩ := (show GoodList S m w from hw)
  subst m
  exact ⟨fun i => ⟨w.get i,hmem _ (w.get_mem i)⟩,List.ofFn_get w⟩

lemma min_spec (hs : S.Finite) (m : ℕ) :
    ∃ t : WithTop ℝ, ∀ b : ℝ, CycleOK S m b ↔ t ≤ (b : WithTop ℝ) := by
  by_cases h : {w | GoodList S m w}.Nonempty
  · obtain ⟨w,hw,H⟩ := Set.exists_min_image _ cycle (good_finite hs m) h
    refine ⟨↑(cycle w), fun b => ?_⟩
    rw [WithTop.coe_le_coe]
    exact ⟨fun ⟨v,hv,he⟩ => (H v hv).trans he,fun he => ⟨w,hw,he⟩⟩
  · refine ⟨⊤,fun b => ⟨fun ⟨w,hw,_⟩ => (h ⟨w,hw⟩).elim,fun ht => ?_⟩⟩
    exact (not_le_of_gt (WithTop.coe_lt_top b) ht).elim

def minCost (S : Set X) (hs : S.Finite) (m : ℕ) : WithTop ℝ :=
  (min_spec hs m).choose
lemma cycle_iff_minCost (hs : S.Finite) (m : ℕ) (b : ℝ) :
    CycleOK S m b ↔ minCost S hs m ≤ (b : WithTop ℝ) :=
  (min_spec hs m).choose_spec b

lemma max_spec (hs : S.Finite) (a : ℝ) :
    ∃ M : ℕ, ∀ k : ℕ, (∃ n : ℕ, CycleOK S (k+n) (a*((k+n:ℕ):ℝ))) ↔ k ≤ M := by
  classical
  let T := {m : ℕ | CycleOK S m (a*m)}
  have ht : T.Finite := by
    apply (Set.finite_Iic hs.toFinset.card).subset
    intro m hm
    obtain ⟨w,⟨he,hnd,hw⟩,_⟩ := (show CycleOK S m (a*m) from hm)
    have sub : w.toFinset ⊆ hs.toFinset := by
      intro x hx
      exact hs.mem_toFinset.mpr (hw _ (List.mem_toFinset.mp hx))
    change m ≤ _
    rw [← he, ← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card sub
  have hn : T.Nonempty := ⟨0,[],by simp [GoodList],by simp [cycle]⟩
  obtain ⟨M,hM,H⟩ := Set.exists_max_image T id ht hn
  refine ⟨M,fun k => ⟨?_,?_⟩⟩
  · rintro ⟨n,h⟩
    exact (Nat.le_add_right k n).trans (H (k+n) h)
  · intro h
    exact ⟨M-k,by rw [Nat.add_sub_of_le h]; exact hM⟩
def maxSize (S : Set X) (hs : S.Finite) (a : ℝ) : ℕ := (max_spec hs a).choose
lemma maxSize_iff (hs : S.Finite) (a : ℝ) (k : ℕ) :
    (∃ n : ℕ, CycleOK S (k+n) (a*((k+n:ℕ):ℝ))) ↔ k ≤ maxSize S hs a :=
  (max_spec hs a).choose_spec k
end
end AK
