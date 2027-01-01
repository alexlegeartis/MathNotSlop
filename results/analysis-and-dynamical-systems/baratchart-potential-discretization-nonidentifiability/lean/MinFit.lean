import MinSeq
import Kernel
import DenseSphere
open Set Filter Metric
open scoped Topology
namespace Baratchart
noncomputable section
open scoped Classical
variable {n N : ℕ} {F : E n → ℝ}
lemma MinSeq.interior (p : MinSeq F N) (hn : 2 ≤ n) (i : Fin N)
    (hi : 0 < p.w i) : ‖p.z i‖ < 1 := by
  by_contra ht
  have he := le_antisymm (p.hz i) (not_lt.mp ht)
  have hx : p.z i ∈ S n 1 := mem_S.mpr he
  have blow : Tendsto (fun k => ker n (p.z i-p.y k i) + Real.log 2) atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨δ,hδ,hd⟩ := scalar_blowup hn (M - Real.log 2)
    filter_upwards [Metric.tendsto_nhds.mp (p.zy i) δ hδ] with k hk
    have hne : p.z i ≠ p.y k i := by
      intro h
      rw [h] at he
      exact (p.hy k i).ne he
    rw [dist_comm,dist_eq_norm] at hk
    have H := hd _ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hk
    change M ≤ scalar n ‖p.z i-p.y k i‖ + Real.log 2
    linarith
  have big := (p.wa i).pos_mul_atTop hi blow
  obtain ⟨k,hk,hb⟩ := ((p.he.eventually (gt_mem_nhds (show err F N < err F N + 1 by linarith))).and
    (big.eventually (eventually_ge_atTop (err F N + 2 + F (p.z i) + Real.log 2)))).exists
  have hl (j : Fin N) (_ : j ∈ Finset.univ) :
      0 ≤ p.a k j * (ker n (p.z i-p.y k j)+Real.log 2) :=
    mul_nonneg (p.ha k j) (by linarith [ker_lower hx (p.hy k j)])
  have H := hb.trans (Finset.single_le_sum hl (Finset.mem_univ i))
  simp_rw [mul_add] at H
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, p.hs, one_mul] at H
  have hu := (abs_le.mp ((p.good k).2 _ hx)).2
  change p.e k < err F N + 1 at hk
  linarith

lemma attained (hn : 2 ≤ n) (hF : ContinuousOn F (S n 1))
    (hne : (errors F N).Nonempty) : ∃ A : Atom n, optimal F N A := by
  obtain ⟨p⟩ := getMinSeq hne
  let y := fun i => if p.w i = 0 then (0:E n) else p.z i
  have hy (i) : ‖y i‖ < 1 := by
    unfold y
    split
    · simp
    · exact p.interior hn i (lt_of_le_of_ne (p.hw i) (Ne.symm (by assumption)))
  let A := paramAtom p.w y p.hw p.total hy
  refine ⟨A,param_card _ _ _ _ _,ge_of_tendsto p.he (Eventually.of_forall fun k => (p.good k).1),?_⟩
  let D := S n 1 \ Set.range p.z
  have bound : ∀ x ∈ D, |potA A x-F x| ≤ err F N := by
    intro x hx
    have lim : Tendsto (fun k => ∑ i, p.a k i * ker n (x-p.y k i)) atTop (𝓝 (potA A x)) := by
      unfold A
      rw [param_pot]
      apply tendsto_finsetSum
      intro i _
      have hne' : x-p.z i ≠ 0 := sub_ne_zero.mpr (fun e => hx.2 ⟨i,e.symm⟩)
      have H := (p.wa i).mul ((ker_contAt hne').tendsto.comp
        ((tendsto_const_nhds (x:=x)).sub (p.zy i)))
      by_cases hw : p.w i = 0
      · simpa only [Function.comp_def, hw, zero_mul] using H
      · simpa only [Function.comp_def, y, if_neg hw] using H
    exact le_of_tendsto_of_tendsto (lim.sub_const (F x)).abs p.he
      (Eventually.of_forall (fun k => (p.good k).2 x hx.1))
  have sub : closure D ⊆ S n 1 :=
    closure_minimal (fun _ hx => hx.1) isClosed_sphere
  have ca : ContinuousOn (potA A) (S n 1) := by
    unfold potA
    exact continuousOn_finsetSum _ fun z hz => continuousOn_const.mul (ker_ctOn (A.inside z hz))
  intro x hx
  exact le_on_closure bound ((ca.sub hF).abs.mono sub) continuousOn_const
    (dense_sphere hn (Set.finite_range p.z) hx)
end
end Baratchart
