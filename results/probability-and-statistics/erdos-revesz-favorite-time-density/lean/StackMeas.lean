import Profile
open Set MeasureTheory
namespace ER
lemma scount_meas (y : ℤ) (b : Bool) (n : ℕ) : Measurable (fun s : Stack => scount s y b n) := by
  induction n with
  | zero => simp [scount,measurable_const]
  | succ n ih =>
    simp_rw [scount_step]
    have h : Measurable (fun s : Stack => s y n) := (measurable_pi_apply n).comp (measurable_pi_apply y)
    exact ih.add (measurable_const.piecewise (measurableSet_eq_fun h measurable_const) measurable_const)

lemma nb_meas (y : ℤ) (b : Bool) (k : ℕ) : Measurable (fun s : Stack => nb s y b k) := by
  classical
  let p := fun (s : Stack) (n : ℕ) => scount s y b n = k
  let P := fun s n => p s n ∨ ¬ ∃ m, p s m
  have Hp (n : ℕ) : MeasurableSet {s | p s n} :=
    measurableSet_eq_fun (scount_meas y b n) measurable_const
  have H : MeasurableSet {s | ∃ n, p s n} := by
    rw [setOf_exists]; exact MeasurableSet.iUnion Hp
  have ex : ∀ s, ∃ n, P s n := by
    intro s
    by_cases e : ∃ n, p s n
    · obtain ⟨n,h⟩ := e; exact ⟨n,Or.inl h⟩
    · exact ⟨0,Or.inr e⟩
  have M : Measurable (fun s => Nat.find (ex s)) :=
    measurable_find (p := P) ex (fun i => (Hp i).union H.compl)
  have sub : Measurable (fun n : ℕ => n-k) := measurable_of_countable _
  have eq : (fun s : Stack => nb s y b k) = fun s => Nat.find (ex s) - k := by
    funext s
    unfold nb
    split
    next e =>
      congr 1
      apply le_antisymm
      · exact Nat.find_min' e ((Nat.find_spec (ex s)).resolve_right (not_not.mpr e))
      · exact Nat.find_min' (ex s) (Or.inl (Nat.find_spec e))
    next e =>
      have h := Nat.find_min' (ex s) (m := 0) (Or.inr e)
      omega
  rw [eq]
  exact sub.comp M

lemma chain_meas (site : ℕ → ℤ) (b : Bool) (imm : ℕ → ℕ) (k i : ℕ) :
    Measurable (fun s : Stack => chain s site b imm k i) := by
  induction i with
  | zero => simp [chain,measurable_const]
  | succ i ih =>
    have H : Measurable (fun p : Stack × ℕ => nb p.1 (site i) b p.2) :=
      measurable_from_prod_countable_left fun n => nb_meas _ _ n
    simp only [chain]
    exact H.comp (measurable_id.prodMk (ih.add (measurable_const (a := imm i))))
lemma lc_meas (x k : ℕ) : Measurable (fun s : Stack => lc s x k) :=
  measurable_pi_lambda _ fun i => chain_meas _ _ _ _ i
lemma rc_meas (x k : ℕ) : Measurable (fun s : Stack => rc s x k) :=
  measurable_pi_lambda _ fun i => chain_meas _ _ _ _ i
end ER
