import CollisionBound
import Mathlib.Analysis.Real.Cardinality
open Filter Set
open scoped Topology
noncomputable section
namespace QB

def J (q : ℝ) : Set ℝ := insert 0 (Set.range (invPow q))
def level (q : ℝ) (n : ℕ) : Set ℝ := (fun k : ℕ => node q n k) '' Iic n
def A (q : ℝ) : Set ℝ := J q ∪ ⋃ n : ℕ, level q n

theorem level_finite (q : ℝ) (n : ℕ) : (level q n).Finite := (Set.finite_Iic n).image _
theorem level_countable (q : ℝ) (n : ℕ) : (level q n).Countable := (level_finite q n).countable
theorem A_countable (q : ℝ) : (A q).Countable := by
  exact ((Set.countable_range (invPow q)).insert 0).union (Set.countable_iUnion (level_countable q))

theorem J_closed {q : ℝ} (hq : 1<q) : IsClosed (J q) := (invPow_tendsto hq).isCompact_insert_range.isClosed

theorem J_subset {q : ℝ} (hq : 1<q) : J q ⊆ Icc (0:ℝ) 1 := by
  intro x hx
  rcases hx with rfl|⟨d,rfl⟩
  · simp
  · exact ⟨le_of_lt (invPow_pos hq d),invPow_le_one hq d⟩

theorem level_subset {q : ℝ} (hq : 1<q) (n : ℕ) : level q n ⊆ Icc (0:ℝ) 1 := by
  rintro x ⟨k,hk,rfl⟩
  exact ⟨node_nonneg hq n k,node_le_one hq hk⟩

theorem A_subset {q : ℝ} (hq : 1<q) : A q ⊆ Icc (0:ℝ) 1 := by
  intro x hx
  rcases hx with h|h
  · exact J_subset hq h
  · obtain ⟨n,hn⟩ := mem_iUnion.mp h
    exact level_subset hq n hn

theorem node_near_j {q : ℝ} (hq : 1<q) {n k : ℕ} (hn : 0<n) (hk : k≤n) :
    |invPow q (n-k)-node q n k| ≤ 1/(q^n-1) := by
  have hq0 : q≠0 := by linarith
  have hpn := hp q hq n hn
  have hpower : q^n=q^k*q^(n-k) := by rw [←pow_add,Nat.add_sub_of_le hk]
  have heq : invPow q (n-k)-node q n k=(1-invPow q (n-k))/(q^n-1) := by
    unfold invPow node
    simp only [inv_pow]
    rw [hpower]
    have hn0 : q^(n-k)*q^k-1≠0 := by rw [mul_comm,←hpower]; exact ne_of_gt hpn
    field_simp [pow_ne_zero _ hq0,hn0,mul_comm (q^(n-k)) (q^k),show q^k*q^(n-k)-1≠0 by rw [←hpower]; exact ne_of_gt hpn]
    <;> ring
  rw [heq,abs_of_nonneg (div_nonneg (sub_nonneg.mpr (invPow_le_one hq _)) hpn.le)]
  exact div_le_div_of_nonneg_right (by linarith [invPow_pos hq (n-k)]) hpn.le

theorem level_near {q : ℝ} (hq : 1<q) {ε : ℝ} (hε : 0<ε) :
    ∃ N, ∀ n≥N, ∀ x∈level q n, ∃ y∈J q, dist x y<ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((node_zero_limit hq 1).eventually_lt_const
    (mul_pos (sub_pos.mpr hq) hε))
  refine ⟨N+1,fun n hn x hx => ?_⟩
  obtain ⟨k,hk,rfl⟩ := hx
  refine ⟨invPow q (n-k),Or.inr ⟨_,rfl⟩,?_⟩
  rw [dist_comm,Real.dist_eq]
  apply lt_of_le_of_lt (node_near_j hq (by omega) hk)
  have H := hN n (by omega)
  unfold node at H
  rw [pow_one] at H
  have H' := (div_lt_iff₀ (hp q hq _ (by omega))).1 H
  apply (div_lt_iff₀ (hp q hq _ (by omega))).2
  have HH : (q-1)*1 < (q-1)*(ε*(q^n-1)) := by nlinarith
  exact lt_of_mul_lt_mul_left HH (sub_nonneg.mpr hq.le)

-- A finite family of levels below N.
def early (L : ℕ → Set ℝ) (N : ℕ) : Set ℝ := ⋃ n ∈ Iio N, L n

theorem early_finite {L : ℕ → Set ℝ} (hL : ∀ n, (L n).Finite) (N : ℕ) : (early L N).Finite :=
  (Set.finite_Iio N).biUnion (fun n hn => hL n)

theorem exclude_finite {F : Set ℝ} (hF : F.Finite) (x : ℝ) :
    ∃ δ>0, ∀ y∈F, dist y x<δ → y=x := by
  have hclosed : IsClosed (F \ {x}) := (hF.subset diff_subset).isClosed
  have hx : x∈(F\{x})ᶜ := by simp
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl x hx
  refine ⟨δ,hδ,fun y hy hdist => ?_⟩
  by_contra hne
  exact (hball hdist) ⟨hy,by simpa using hne⟩

-- Outside the limiting closed set, all sufficiently late levels avoid a neighborhood.
theorem tail_avoid {J0 : Set ℝ} {L : ℕ → Set ℝ} (hJ : IsClosed J0)
    (hnear : ∀ ε>0, ∃ N, ∀ n≥N, ∀ x∈L n, ∃ y∈J0, dist x y<ε) {x : ℝ} (hx : x∉J0) :
    ∃ δ>0, ∃ N, ∀ n≥N, ∀ y∈L n, ¬dist y x<δ := by
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hJ.isOpen_compl x hx
  obtain ⟨N,hN⟩ := hnear (δ/2) (by linarith)
  refine ⟨δ/2,by linarith,N,fun n hn y hy hdist => ?_⟩
  obtain ⟨z,hz,hzy⟩ := hN n hn y hy
  have HH : dist z x < δ := by
    rw [dist_comm y z] at hzy
    linarith [dist_triangle z y x]
  exact (hball HH) hz

theorem outside_isolated {J0 : Set ℝ} {L : ℕ → Set ℝ} (hJ : IsClosed J0)
    (hL : ∀ n, (L n).Finite)
    (hnear : ∀ ε>0, ∃ N, ∀ n≥N, ∀ x∈L n, ∃ y∈J0, dist x y<ε) {x : ℝ} (hx : x∉J0) :
    ∃ δ>0, ∀ y∈J0∪⋃ n, L n, dist y x<δ → y=x := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hJ.isOpen_compl x hx
  obtain ⟨s,hs,N,hN⟩ := tail_avoid hJ hnear hx
  obtain ⟨t,ht,hT⟩ := exclude_finite (early_finite hL N) x
  refine ⟨min r (min s t),lt_min hr (lt_min hs ht),fun y hy hdist => ?_⟩
  have hd := lt_min_iff.mp hdist
  have hd' := lt_min_iff.mp hd.2
  rcases hy with hy|hy
  · exact False.elim ((hball hd.1) hy)
  · obtain ⟨n,hn⟩ := mem_iUnion.mp hy
    by_cases h : n<N
    · exact hT y (mem_iUnion₂.mpr ⟨n,h,hn⟩) hd'.2
    · exact False.elim (hN n (by omega) y hn hd'.1)

theorem sampled_closed {J0 : Set ℝ} {L : ℕ → Set ℝ} (hJ : IsClosed J0)
    (hL : ∀ n, (L n).Finite)
    (hnear : ∀ ε>0, ∃ N, ∀ n≥N, ∀ x∈L n, ∃ y∈J0, dist x y<ε) : IsClosed (J0∪⋃ n, L n) := by
  rw [←closure_subset_iff_isClosed]
  intro x hx
  by_cases hxj : x∈J0
  · exact Or.inl hxj
  obtain ⟨δ,hδ,hD⟩ := outside_isolated hJ hL hnear hxj
  obtain ⟨y,hy,hdy⟩ := Metric.mem_closure_iff.mp hx δ hδ
  rw [dist_comm] at hdy
  rwa [hD y hy hdy] at hy

theorem A_closed {q : ℝ} (hq : 1<q) : IsClosed (A q) :=
  sampled_closed (J_closed hq) (level_finite q) (fun ε hε => level_near hq hε)

-- Uniform smallness on high levels makes a residual continuous at the limiting set.
theorem residual_continuous {J0 : Set ℝ} {L : ℕ → Set ℝ} (hJ : IsClosed J0)
    (hL : ∀ n, (L n).Finite)
    (hnear : ∀ ε>0, ∃ N, ∀ n≥N, ∀ x∈L n, ∃ y∈J0, dist x y<ε)
    {g : ℝ→ℝ} (hg : ∀ x∈J0, g x=0)
    (hsmall : ∀ ε>0, ∃ N, ∀ n≥N, ∀ x∈L n, |g x|<ε) :
    ContinuousOn g (J0∪⋃ n, L n) := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  by_cases hxj : x∈J0
  · obtain ⟨N,hN⟩ := hsmall ε hε
    obtain ⟨δ,hδ,hD⟩ := exclude_finite (early_finite hL N) x
    refine ⟨δ,hδ,fun y hy hdist => ?_⟩
    rw [hg x hxj,Real.dist_eq,sub_zero]
    rcases hy with hy|hy
    · rw [hg y hy,abs_zero]; exact hε
    · obtain ⟨n,hn⟩ := mem_iUnion.mp hy
      by_cases h : n<N
      · rw [hD y (mem_iUnion₂.mpr ⟨n,h,hn⟩) hdist,hg x hxj,abs_zero]; exact hε
      · exact hN n (by omega) y hn
  · obtain ⟨δ,hδ,hD⟩ := outside_isolated hJ hL hnear hxj
    refine ⟨δ,hδ,fun y hy hdist => ?_⟩
    rw [hD y hy hdist,dist_self]; exact hε

end QB
