import TailCount
namespace ZB
lemma tail_relabel {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommSemiring R]
    (z : ι → ℕ) (w : κ → ℕ) (e : ι ≃ κ)
    (hd : ∀ a b, Nat.dist (z a) (z b) = Nat.dist (w (e a)) (w (e b)))
    (i : ι) (m : ℕ) (v : R) :
    tailPoly z i m v = tailPoly w (e i) m v := by
  induction m using Nat.strong_induction_on generalizing i with
  | h m ih =>
    rw [tail_recurrence z, tail_recurrence w]
    congr 2
    refine Finset.sum_congr rfl ?_
    intro a _
    refine Fintype.sum_equiv e _ _ ?_
    intro j
    have lt : m - (a.val+1) < m := by have := a.isLt; omega
    rw [hd i j, ih _ lt j]
end ZB
