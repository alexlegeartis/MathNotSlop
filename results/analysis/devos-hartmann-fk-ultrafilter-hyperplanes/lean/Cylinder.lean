import Mathlib.Analysis.Real.OfDigits
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Tactic
open Set Filter Topology
namespace FKHyper
noncomputable section
lemma prefix_in_open {U : Set (ℕ → Bool)} (ho : IsOpen U) {x : ℕ → Bool} (hx : x ∈ U) :
    ∃ n : ℕ, ∀ y : ℕ → Bool, (∀ i < n, y i = x i) → y ∈ U := by
  by_contra! h
  choose y hy hout using h
  have H : Tendsto y atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with k hk
    exact (hy k i hk).symm
  obtain ⟨k,hk⟩ := (H.eventually (ho.mem_nhds hx)).exists
  exact hout k hk

def binaryReal (x : ℕ → Bool) := Real.ofDigits (b := 2) (fun i => if x i then 1 else 0)
lemma binaryReal_continuous : Continuous binaryReal := by
  refine Real.continuous_ofDigits.comp (f := fun x : ℕ → Bool => fun i => if x i then (1:Fin 2) else 0) ?_
  apply continuous_pi
  intro i
  exact (continuous_of_discreteTopology (f := fun b : Bool => if b then (1:Fin 2) else 0)).comp
    (continuous_apply i (A:=fun _ : ℕ => Bool))

lemma binaryReal_quasi {U : Set (ℕ → Bool)} (ho : IsOpen U) (hne : U.Nonempty) :
    (interior (binaryReal '' U)).Nonempty := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨n,hn⟩ := prefix_in_open ho hx
  let a := fun i => if x i then (1:Fin 2) else 0
  let c := ∑ i ∈ Finset.range n, Real.ofDigitsTerm a i
  let d := ((2:ℝ)^n)⁻¹
  have hd : 0 < d := by unfold d; positivity
  have sub : Ioo c (c+d) ⊆ binaryReal '' U := by
    intro u hu
    let r := (u-c)/d
    have hr : r ∈ Ico (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hu.1.le) hd.le,(div_lt_iff₀ hd).mpr (by linarith [hu.2])⟩
    let y := fun i : ℕ => if i < n then x i else decide (Real.digits r 2 (i-n) = 1)
    let b := fun i => if y i then (1:Fin 2) else 0
    refine ⟨y,hn y (by intro i hi; simp [y,hi]),?_⟩
    have hp : (∑ i ∈ Finset.range n, Real.ofDigitsTerm b i) = c := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Real.ofDigitsTerm,a,b,y,Finset.mem_range.mp hi]
    have ht : (fun i => b (i+n)) = Real.digits r 2 := by
      funext i
      simp only [b,y,if_neg (show ¬i+n<n by omega),Nat.add_sub_cancel,decide_eq_true_eq]
      generalize Real.digits r 2 i = j
      fin_cases j <;> decide
    change Real.ofDigits b = u
    rw [Real.ofDigits_eq_sum_add_ofDigits b n,hp,ht,Real.ofDigits_digits (by decide) hr]
    norm_num only [Nat.cast_ofNat]
    change c + d * ((u-c)/d) = u
    rw [mul_div_cancel₀ _ hd.ne']
    ring
  exact (Set.nonempty_Ioo.mpr (show c < c+d by linarith)).mono
    (interior_maximal sub isOpen_Ioo)

lemma binaryReal_pull {s : Set ℝ} (h : IsMeagre s) : IsMeagre (binaryReal ⁻¹' s) := by
  obtain ⟨S,hS,hc,hs⟩ := isMeagre_iff_countable_union_isNowhereDense.mp h
  refine isMeagre_iff_countable_union_isNowhereDense.mpr
    ⟨(fun t => binaryReal ⁻¹' t) '' S,?_,hc.image _,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    let V := interior (closure (binaryReal ⁻¹' t))
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hi := binaryReal_quasi (U:=V) isOpen_interior ⟨x,hx⟩
    have sub : binaryReal '' V ⊆ closure t := by
      rintro _ ⟨y,hy,rfl⟩
      exact closure_minimal (preimage_mono subset_closure)
        (isClosed_closure.preimage binaryReal_continuous) (interior_subset hy)
    have H := hi.mono (interior_mono sub)
    rw [show interior (closure t) = ∅ from hS t ht] at H
    exact H.ne_empty rfl
  · intro x hx
    obtain ⟨t,ht,hxt⟩ := hs hx
    exact ⟨_,⟨t,ht,rfl⟩,hxt⟩
end
end FKHyper
