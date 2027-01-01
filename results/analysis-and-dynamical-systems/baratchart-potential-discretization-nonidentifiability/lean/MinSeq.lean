import Params
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Sequences
open Set Filter Metric
open scoped Topology
namespace Baratchart
noncomputable section
variable {n N : ℕ} {F : E n → ℝ}
structure MinSeq (F : E n → ℝ) (N : ℕ) where
  a : ℕ → Fin N → ℝ
  y : ℕ → Fin N → E n
  w : Fin N → ℝ
  z : Fin N → E n
  e : ℕ → ℝ
  ha : ∀ k i, 0 ≤ a k i
  hs : ∀ k, ∑ i, a k i = 1
  hy : ∀ k i, ‖y k i‖ < 1
  hw : ∀ i, 0 ≤ w i
  hz : ∀ i, ‖z i‖ ≤ 1
  wa : ∀ i, Tendsto (fun k => a k i) atTop (𝓝 (w i))
  zy : ∀ i, Tendsto (fun k => y k i) atTop (𝓝 (z i))
  he : Tendsto e atTop (𝓝 (err F N))
  good : ∀ k, 0 ≤ e k ∧ ∀ x ∈ S n 1, |(∑ i, a k i * ker n (x-y k i))-F x| ≤ e k

lemma getMinSeq (h : (errors F N).Nonempty) : Nonempty (MinSeq F N) := by
  have hb : BddBelow (errors F N) := by
    refine ⟨0, ?_⟩
    rintro e ⟨A,_,hg⟩
    exact hg.1
  obtain ⟨e,_,he,hg⟩ := exists_seq_tendsto_sInf h hb
  have aux (k : ℕ) : ∃ A : Atom n, atomCount A ≤ N ∧ Fits F A (e k) := hg k
  choose A hA hfit using aux
  choose a y ha hs hy hsum using fun k => pad (A k) (hA k)
  let W := (Set.univ : Set (Fin N)).pi (fun _ => Icc (0:ℝ) 1)
  let Z := (Set.univ : Set (Fin N)).pi (fun _ => closedBall (0:E n) 1)
  have cw : IsCompact W := isCompact_univ_pi (fun _ => isCompact_Icc)
  have cz : IsCompact Z := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  have hm (k : ℕ) : (a k,y k) ∈ W ×ˢ Z := by
    constructor
    · intro i _
      exact ⟨ha k i,(Finset.single_le_sum (f:=a k) (fun j _ => ha k j) (Finset.mem_univ i)).trans_eq (hs k)⟩
    · intro i _
      exact mem_closedBall.mpr (by simpa using (hy k i).le)
  obtain ⟨p,hp,φ,hφ,ht⟩ := (cw.prod cz).tendsto_subseq (x:=fun k => (a k,y k)) hm
  refine ⟨⟨a ∘ φ,y ∘ φ,p.1,p.2,e ∘ φ,fun k => ha _,fun k => hs _,fun k => hy _,
    fun i => (hp.1 i (mem_univ i)).1,?_,?_,?_,he.comp hφ.tendsto_atTop,?_⟩⟩
  · intro i
    simpa using mem_closedBall.mp (hp.2 i (mem_univ i))
  · intro i
    exact (tendsto_pi_nhds.mp ht.fst_nhds) i
  · intro i
    exact (tendsto_pi_nhds.mp ht.snd_nhds) i
  · intro k
    refine ⟨(hfit (φ k)).1,?_⟩
    intro x hx
    have H := hsum (φ k) (fun z => ker n (x-z))
    exact (show |(∑ i, a (φ k) i * ker n (x-y (φ k) i))-F x| ≤ e (φ k) by
      rw [H]; exact (hfit (φ k)).2 x hx)

lemma MinSeq.total (p : MinSeq F N) : ∑ i, p.w i = 1 := by
  have H : Tendsto (fun k => ∑ i, p.a k i) atTop (𝓝 (∑ i, p.w i)) :=
    tendsto_finsetSum _ (fun i _ => p.wa i)
  simp_rw [p.hs] at H
  exact tendsto_nhds_unique H tendsto_const_nhds
end
end Baratchart
