import Global
namespace ZB
open Finset

/-- The finite recurrence as an executable natural-number function. -/
def recH {ι : Type*} [Fintype ι] (z : ι→ℕ) (v : ℕ) (i : ι) (m : ℕ) : ℕ :=
  1+v*∑ a : Fin m, ∑ j : ι, if Nat.dist (z i) (z j)≤a.val+1 then recH z v j (m-(a.val+1)) else 0
termination_by m
decreasing_by have ha := a.isLt; omega

lemma recH_spec {ι : Type*} [Fintype ι] (z : ι→ℕ) (v : ℕ) (i : ι) (m : ℕ) : recH z v i m = tailPoly z i m v := by
  induction m using Nat.strong_induction_on generalizing i with
  | h m ih =>
    rw [recH,tail_recurrence]
    congr 2
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro j hj
    by_cases H : Nat.dist (z i) (z j)≤a.val+1
    · rw [if_pos H,if_pos H,ih _ (by have ha := a.isLt; omega)]
    · simp [H]

/-- A direct executable evaluation of the fixed-set sum. For each fixed set,
    tabulating recH by increasing lengths avoids recomputation. -/
def countRec (n u v : ℕ) : ℕ :=
  ∑ S : Finset (Fin n), if h : S.Nonempty then (u*v)^S.card * (recH (label S) v (lo S h) (leftLen S h) * recH (label S) v (hi S h) (rightLen S h)) else 1

lemma countRec_spec (n u v : ℕ) : countRec n u v = countPoly n u v := by
  rw [count_fixed_sets]
  unfold countRec
  apply Finset.sum_congr rfl
  intro S hS
  unfold fixedTerm
  by_cases h : S.Nonempty
  · rw [dif_pos h,dif_pos h,recH_spec,recH_spec]
  · simp [h]

end ZB
