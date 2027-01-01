import Envelope
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
open Set Filter Function
open scoped Topology
namespace DST
noncomputable section

variable {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]

lemma not_eqc_witness (T : C(X,X)) (hT : ¬ UEq (T : X→X)) :
    ∃ ε>0, ∀ δ>0, ∃ a b : X, ∃ j : ℕ,
      dist a b<δ ∧ ε<dist ((T : X→X)^[j] a) ((T : X→X)^[j] b) := by
  unfold UEq at hT
  push_neg at hT
  obtain ⟨ε,hε,H⟩ := hT
  refine ⟨ε/2,by linarith,?_⟩
  intro δ hδ
  obtain ⟨a,b,hab,j,hj⟩ := H δ hδ
  exact ⟨a,b,j,hab,by linarith⟩

/-- Choose witnesses with arbitrarily late separating times, before
taking a compactness subsequence. -/
lemma witness_sequence (T : C(X,X)) (hT : ¬ UEq (T : X→X)) :
    ∃ (ε : ℝ) (a b : ℕ→X) (j : ℕ→ℕ), 0<ε ∧
      (∀ k,dist (a k) (b k)<1/((k:ℝ)+1)) ∧
      (∀ k,k≤j k) ∧
      (∀ k,ε<dist ((T : X→X)^[j k] (a k)) ((T : X→X)^[j k] (b k))) := by
  obtain ⟨ε,hε,H⟩ := not_eqc_witness T hT
  have Hk (k : ℕ) : ∃ a b : X, ∃ j : ℕ, dist a b<1/((k:ℝ)+1) ∧ k≤j ∧
      ε<dist ((T : X→X)^[j] a) ((T : X→X)^[j] b) := by
    obtain ⟨δ,hδ,J⟩ := finite_initial_uniform T ε hε k
    obtain ⟨a,b,j,hab,hj⟩ := H (min δ (1/((k:ℝ)+1))) (lt_min hδ (by positivity))
    refine ⟨a,b,j,hab.trans_le (min_le_right _ _),?_,hj⟩
    by_contra hn
    exact (not_lt_of_ge hj.le) (J a b (hab.trans_le (min_le_left _ _)) j (Nat.lt_of_not_ge hn))
  choose a b j hab hj hg using Hk
  exact ⟨ε,a,b,j,hε,hab,hj,hg⟩

lemma common_limit_witness (T : C(X,X)) (hT : ¬ UEq (T : X→X)) :
    ∃ (ε : ℝ) (a b : ℕ→X) (j : ℕ→ℕ) (x : X),
      0<ε ∧ Tendsto a atTop (𝓝 x) ∧ Tendsto b atTop (𝓝 x) ∧
      (∀ k,k≤j k) ∧
      (∀ k,ε<dist ((T : X→X)^[j k] (a k)) ((T : X→X)^[j k] (b k))) := by
  obtain ⟨ε,a,b,j,hε,hab,hj,hg⟩ := witness_sequence T hT
  obtain ⟨x,φ,hφ,hA⟩ := CompactSpace.tendsto_subseq a
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hzero : Tendsto (fun n : ℕ=>1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hD : Tendsto (fun n=>dist (a (φ n)) (b (φ n))) atTop (𝓝 0) :=
    squeeze_zero (fun _=>dist_nonneg) (fun n=>(hab (φ n)).le) (hzero.comp hφtop)
  have hB : Tendsto (b ∘ φ) atTop (𝓝 x) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have H := (tendsto_iff_dist_tendsto_zero.mp hA)
    have HH : Tendsto (fun n=>dist (a (φ n)) (b (φ n))+dist (a (φ n)) x) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,add_zero] using hD.add H
    apply squeeze_zero (fun _=>dist_nonneg) ?_ HH
    intro n
    change dist (b (φ n)) x ≤ dist (a (φ n)) (b (φ n))+dist (a (φ n)) x
    rw [dist_comm (a (φ n)) (b (φ n))]
    exact dist_triangle _ _ _
  exact ⟨ε,a ∘ φ,b ∘ φ,j ∘ φ,x,hε,hA,hB,fun k=>(hφ.id_le k).trans (hj (φ k)),fun k=>hg (φ k)⟩

lemma not_eqc_infinite (T : C(X,X)) (hT : ¬ UEq (T : X→X)) : Infinite X := by
  obtain ⟨ε,a,b,j,x,hε,ha,hb,hj,hg⟩ := common_limit_witness T hT
  by_contra! h
  letI : Finite X := h
  have hA : ∀ᶠ n in atTop,a n=x :=
    ha ((isOpen_discrete {x}).mem_nhds (Set.mem_singleton x))
  have hB : ∀ᶠ n in atTop,b n=x :=
    hb ((isOpen_discrete {x}).mem_nhds (Set.mem_singleton x))
  obtain ⟨n,hna,hnb⟩ := (hA.and hB).exists
  have H := hg n
  rw [hna,hnb,dist_self] at H
  exact (not_lt_of_ge hε.le) H

#print axioms common_limit_witness
#print axioms not_eqc_infinite
end
end DST
