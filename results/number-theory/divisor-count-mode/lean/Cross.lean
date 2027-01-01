import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
open Filter Topology
lemma crossingSeq (f g : ℕ → ℝ) (hf : Tendsto f atTop atTop)
    (hg : Tendsto g atTop atTop)
    (hs : Tendsto (fun n => f (n+1) - f n) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      Tendsto (fun m => f (k m) - g m) atTop (𝓝 0) := by
  classical
  have ex (m : ℕ) : ∃ n, g m ≤ f (n+1) :=
    ((hf.comp (tendsto_add_atTop_nat 1)).eventually (eventually_ge_atTop (g m))).exists
  let n := fun m => Nat.find (ex m)
  have hn (m) : g m ≤ f (n m + 1) := Nat.find_spec (ex m)
  have ht : Tendsto n atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    obtain ⟨C,hC⟩ := (Set.finite_range (fun i : Fin (b+1) => f (i.val+1))).bddAbove
    filter_upwards [hg.eventually (eventually_gt_atTop C)] with m hm
    by_contra! h
    exact hm.not_ge ((hn m).trans (hC ⟨⟨n m, by omega⟩,rfl⟩))
  refine ⟨fun m => n m+1, (tendsto_add_atTop_nat 1).comp ht, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hs.comp ht)
  · exact Eventually.of_forall fun m => sub_nonneg.mpr (hn m)
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with m h
    have hh : ¬ g m ≤ f (n m - 1 + 1) := Nat.find_min (ex m) (show n m - 1 < n m by omega)
    rw [Nat.sub_add_cancel h] at hh
    exact sub_le_sub_left (le_of_not_ge hh) _
