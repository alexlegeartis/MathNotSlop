import Geometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Interval.Set.Infinite
open Set Metric
namespace Baratchart
noncomputable section
variable {n : ℕ}

private def sideD (i : Fin n) (c s : ℝ) (F : Finset (E n)) :=
  {y : E n | 0 < (y i - c) / s ∧ y ∉ F}

private lemma side_conn (hn : 2 ≤ n) (i : Fin n) (c s : ℝ) (hs : s ≠ 0)
    (F : Finset (E n)) : IsConnected (sideD i c s F) := by
  classical
  let e : E n := EuclideanSpace.single i 1
  let f := fun x : E n => x + (c + s * Real.exp (x i) - x i) • e
  have hc : Continuous f := by
    have hi := PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i
    exact continuous_id.add
      ((continuous_const.add (continuous_const.mul (Real.continuous_exp.comp hi))).sub hi |>.smul continuous_const)
  have he (x : E n) : f x i = c + s * Real.exp (x i) := by
    simp [f,e,EuclideanSpace.single_apply] <;> ring
  have hj : Function.Injective f := by
    intro x y h
    have hi := congrArg (fun z : E n => z i) h
    change f x i = f y i at hi
    rw [he,he] at hi
    have heq := Real.exp_injective (mul_left_cancel₀ hs (add_left_cancel hi))
    unfold f at h
    rw [heq] at h
    exact add_right_cancel h
  have hd : 1 < Module.rank ℝ (E n) :=
    Module.one_lt_rank_of_one_lt_finrank (by simpa [E] using (show 1 < n from hn))
  have H := ((F.countable_toSet.preimage hj).isConnected_compl_of_one_lt_rank hd).image f hc.continuousOn
  suffices hh : f '' (f ⁻¹' (↑F : Set (E n)))ᶜ = sideD i c s F by rwa [hh] at H
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨?_,hx⟩
    rw [he,add_sub_cancel_left,mul_div_cancel_left₀ _ hs]
    exact Real.exp_pos _
  · rintro ⟨hy,hF⟩
    let x := y + (Real.log ((y i-c)/s) - y i) • e
    have hx : x i = Real.log ((y i-c)/s) := by
      simp [x,e,EuclideanSpace.single_apply] <;> ring
    have hxy : f x = y := by
      ext j
      by_cases hj : j = i
      · subst j
        rw [he,hx,Real.exp_log hy,mul_div_cancel₀ _ hs]
        ring
      · simp [f,x,e,EuclideanSpace.single_apply,hj]
    exact ⟨x,show f x ∉ F from by rw [hxy]; exact hF,hxy⟩

private lemma side_cl (i : Fin n) (c s : ℝ) (hs : |s| = 1) (F : Finset (E n))
    (y : E n) (hy : y i = c) : y ∈ closure (sideD i c s F) := by
  classical
  have hn : s ≠ 0 := by intro h; simp [h] at hs
  apply Metric.mem_closure_iff.mpr
  intro ε he
  let g := fun z : E n => (z i-c)/s
  obtain ⟨t,ht,ht'⟩ := Set.not_subset.mp
    (show ¬ Ioo 0 ε ⊆ g '' (↑F : Set (E n)) from fun h =>
      (Set.Ioo_infinite he) ((F.finite_toSet.image g).subset h))
  let z := y + EuclideanSpace.single i (s*t)
  have hz : g z = t := by
    simp [g,z,EuclideanSpace.single_apply,hy,hn]
  refine ⟨z,⟨show 0 < g z by rw [hz]; exact ht.1,fun h => ht' ⟨z,h,hz⟩⟩,?_⟩
  rw [dist_comm,dist_eq_norm]
  simpa [z,EuclideanSpace.norm_single,Real.norm_eq_abs,abs_mul,hs,abs_of_pos ht.1] using ht.2

lemma disk_union_connected (hn : 2 ≤ n) (c d : ℝ) (F : Finset (E n)) :
    IsConnected ((disk n c d ∪ (↑F : Set (E n)))ᶜ) := by
  classical
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  let g := fun z : E n => (z - ctr n c) j
  obtain ⟨t,ht,hf⟩ := Set.not_subset.mp
    (show ¬ Ioi d ⊆ g '' (↑F : Set (E n)) from fun h =>
      (Set.Ioi_infinite d) ((F.finite_toSet.image g).subset h))
  let z := ctr n c + EuclideanSpace.single j t
  have hz : g z = t := by simp [g,z,EuclideanSpace.single_apply]
  have hi : z i = c := by
    have h : 0 < n := by omega
    simp [z,ctr,h,EuclideanSpace.single_apply,hij,i,j]
  let U := (disk n c d ∪ (↑F : Set (E n)))ᶜ
  have zu : z ∈ U := by
    rintro (hh|hh)
    · have h : ‖z-ctr n c‖ ≤ d := by simpa [mem_closedBall,dist_eq_norm] using hh.2
      have h' : |g z| ≤ d := by
        simpa [g,Real.norm_eq_abs] using (PiLp.norm_apply_le (z-ctr n c) j).trans h
      rw [hz] at h'
      exact (not_le.mpr ht) ((le_abs_self t).trans h')
    · exact hf ⟨z,hh,hz⟩
  let T := fun s : ℝ => insert z (sideD i c s F)
  have pc (s : ℝ) (hs : |s| = 1) : IsPreconnected (T s) := by
    have h : s ≠ 0 := by intro hh; simp [hh] at hs
    exact (side_conn hn i c s h F).isPreconnected.subset_closure (subset_insert _ _)
      (insert_subset (side_cl i c s hs F z hi) subset_closure)
  have sub (s : ℝ) : T s ⊆ U := by
    refine insert_subset zu ?_
    rintro y ⟨hy,hF⟩ (hh|hh)
    · have e : y i = c := hh.1 i rfl
      simp [e] at hy
    · exact hF hh
  have H := (pc 1 (by norm_num)).union z (mem_insert _ _) (mem_insert _ _) (pc (-1) (by norm_num))
  refine ⟨⟨z,zu⟩,H.subset_closure (union_subset (sub _) (sub _)) ?_⟩
  intro x hx
  have hF : x ∉ F := fun h => hx (Or.inr h)
  rcases lt_trichotomy (x i) c with h|h|h
  · exact subset_closure (Or.inr (mem_insert_of_mem _ ⟨by simp <;> linarith,hF⟩))
  · exact closure_mono (show sideD i c 1 F ⊆ T 1 ∪ T (-1) from
      (subset_insert _ _).trans subset_union_left) (side_cl i c 1 (by norm_num) F x h)
  · exact subset_closure (Or.inl (mem_insert_of_mem _ ⟨by simpa using h,hF⟩))
end
end Baratchart
