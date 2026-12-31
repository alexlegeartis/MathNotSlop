import Rules
open Set Metric
open scoped RealInnerProductSpace
namespace SOJ
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {P Q : Type*} [Finite P] [Finite Q]

/-- Seed includes a genuine body fragment, neighborhoods of every site, and
all observed minus intersections. It need not itself be convex. -/
structure SeedOK (D : Data E P Q) (S : Set E) : Prop where
  compact : IsCompact S
  full : (interior S).Nonempty
  plus : ∀ i, D.p i ∈ interior S
  minus : ∀ j, D.q j ∈ interior S
  includeI : ∀ j, D.I j ⊆ S

/-- The version allowing a plus site on the boundary of the competitor.
The symmetrized union itself forces that site to belong to the competitor. -/
def WeakRealizes (D : Data E P Q) (K : Set E) : Prop :=
  Body K ∧ (∀ i, K ∪ reflect (D.p i) K = D.U i) ∧
  (∀ j, D.q j ∈ interior K ∧ K ∩ reflect (D.q j) K = D.I j)

structure WeakSeedOK (D : Data E P Q) (S : Set E) : Prop where
  compact : IsCompact S
  full : (interior S).Nonempty
  minus : ∀ j, D.q j ∈ interior S
  includeI : ∀ j, D.I j ⊆ S

theorem realizes_weak {D : Data E P Q} {M : Set E} (h : Realizes D M) :
    WeakRealizes D M := ⟨h.1,fun i=>(h.2.1 i).2,h.2.2⟩

theorem weak_strict {D : Data E P Q} {M S : Set E} (h : WeakRealizes D M)
    (hS : SeedOK D S) (hinc : S ⊆ M) : Realizes D M :=
  ⟨h.1,fun i=>⟨interior_mono hinc (hS.plus i),h.2.1 i⟩,h.2.2⟩

theorem seed_weak {D : Data E P Q} {S : Set E} (h : SeedOK D S) : WeakSeedOK D S :=
  ⟨h.compact,h.full,h.minus,h.includeI⟩

def half (q v : E) : Set E := {x | ⟪v,x-q⟫ ≤ 1}

theorem half_closed (q v : E) : IsClosed (half q v) := by
  exact isClosed_le (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const

theorem half_convex (q v : E) : Convex ℝ (half q v) := by
  intro x hx y hy a b ha hb hab
  change ⟪v,x-q⟫ ≤ 1 at hx
  change ⟪v,y-q⟫ ≤ 1 at hy
  change ⟪v,a • x+b • y-q⟫ ≤ 1
  have he : a • x+b • y-q = a • (x-q)+b • (y-q) := by
    calc
      _ = a • x+b • y-(a+b) • q := by rw [hab,one_smul]
      _ = _ := by module
  rw [he,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  calc
    _ ≤ a*1+b*1 := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by linarith

theorem reconstruct_necessary_weak {D : Data E P Q} (A : Samples D)
    {S : Set E} (B : Mand S) {H M : Set E}
    (hM : WeakRealizes D M) (hS : S ⊆ M) (hH : M ⊆ H) :
    ∃ σ, Valid A B H σ := by
  classical
  rcases hM with ⟨hb,hp,hq⟩
  let σ : Var P Q → Bool := fun x => match x with
    | none => false
    | some (.inl (i,n)) => if A.plus i n ∈ M then true else false
    | some (.inr (j,n)) => if A.minusDual j n ∈ polar (shift (D.q j) M) then true else false
  have hpt : ∀ s : PointSlot P, pointAt A B s (σ (pointVar s)) ∈ M := by
    intro s
    cases s with
    | inl n =>
      exact hS (B.sub ⟨n,rfl⟩)
    | inr i =>
      rcases i with ⟨i,n⟩
      have hu := A.plus_sub i ⟨n,rfl⟩
      rw [← hp i] at hu
      by_cases hm : A.plus i n ∈ M
      · simpa [pointAt,pointVar,σ,hm] using hm
      · have hr : A.plus i n ∈ reflect (D.p i) M := hu.resolve_left hm
        simp only [pointAt,pointVar,σ,hm,if_false,Bool.false_eq_true]
        exact hr
  have hpl : ∀ j : Q×ℕ, normalAt A j (σ (planeVar j)) ∈ polar (shift (D.q j.1) M) := by
    rintro ⟨j,n⟩
    let N := shift (D.q j) M
    have hz : (0:E) ∈ interior N := shift_zero_interior (hq j).1
    have hcv : Convex ℝ N := shift_convex _ hb.convex
    have hcl : IsClosed N := shift_closed _ hb.compact.isClosed
    have hv := A.dual_sub j (show A.minusDual j n ∈ range (A.minusDual j) from ⟨n,rfl⟩)
    change A.minusDual j n ∈ (polar (shift (D.q j) (D.I j))).extremePoints ℝ at hv
    rw [← (hq j).2,shift_inter_reflect] at hv
    have hs := extreme_sign hcv hcl hz hv
    by_cases hm : A.minusDual j n ∈ polar N
    · simpa [normalAt,planeVar,σ,N,hm] using hm
    · have hnot : A.minusDual j n ∉ polar (shift (D.q j) M) := hm
      have hn : A.minusDual j n ∈ reflect 0 (polar N) := hs.resolve_left hm
      have hneg : -A.minusDual j n ∈ polar N := by simpa [reflect] using hn
      simpa [normalAt,planeVar,σ,N,hnot] using hneg
  refine ⟨σ,?_⟩
  intro r
  cases r with
  | point s =>
    exact ⟨hH (hpt s),fun i => hp i ▸ Or.inl (hpt s)⟩
  | pair s t =>
    intro i z hz
    rw [← hp i]
    exact Or.inl (hb.convex.segment_subset (hpt s) (hpt t) hz)
  | plane s j =>
    have hmem : pointAt A B s (σ (pointVar s)) - D.q j.1 ∈ shift (D.q j.1) M := by
      change pointAt A B s (σ (pointVar s)) - D.q j.1 + D.q j.1 ∈ M
      simpa using hpt s
    exact hpl j _ hmem

theorem reconstruct_sufficient_weak {D : Data E P Q} (hD : Consistent D) (A : Samples D)
    {S : Set E} (hS : WeakSeedOK D S) (B : Mand S) {H : Set E} (hcH : Convex ℝ H) (hclH : IsClosed H)
    {σ : Var P Q → Bool} (hσ : Valid A B H σ) :
    ∃ M, WeakRealizes D M ∧ S ⊆ M ∧ M ⊆ H := by
  let T := selected A B σ
  let M := closure (convexHull ℝ T)
  have hT : T ⊆ M := (subset_convexHull ℝ T).trans subset_closure
  have hclM : IsClosed M := isClosed_closure
  have hcvM : Convex ℝ M := (convex_convexHull ℝ T).closure
  have hSinc : S ⊆ M := B.dense.trans (closure_minimal ((selected_mand A B σ).trans hT) hclM)
  have hMbound : Bornology.IsBounded M := by
    have hSplus : IsCompact (S ∪ ⋃ i, D.U i) :=
      hS.compact.union (isCompact_iUnion (fun i=>compact_plus hD i))
    have ht : T ⊆ S ∪ ⋃ i, D.U i := by
      rintro x ⟨s,rfl⟩
      cases s with
      | inl n => exact Or.inl (B.sub ⟨n,rfl⟩)
      | inr j =>
        exact Or.inr (mem_iUnion.mpr ⟨j.1,selected_in_U hσ j.1 ⟨.inr j,rfl⟩⟩)
    exact (isBounded_convexHull.mpr (hSplus.isBounded.subset ht)).closure
  have hcompM : IsCompact M := Metric.isCompact_of_isClosed_isBounded hclM hMbound
  have hfullM : (interior M).Nonempty := hS.full.mono (interior_mono hSinc)
  have hHin : M ⊆ H := closure_minimal (convexHull_min (selected_in_H hσ) hcH) hclH
  have hq0 (j : Q) : D.q j ∈ interior M := interior_mono hSinc (hS.minus j)
  refine ⟨M,⟨⟨hcompM,hcvM,hfullM⟩,?_,?_⟩,hSinc,hHin⟩
  · intro i
    have hMU : M ⊆ D.U i := by
      obtain ⟨K,hK,hkp,hkq⟩ := hD
      rw [← (hkp i).2]
      apply visibility hK.convex (reflect_convex _ hK.convex) hK.compact.isClosed
        (reflect_closed _ hK.compact.isClosed)
      rw [(hkp i).2]
      exact selected_visible hσ i
    have hMRU : reflect (D.p i) M ⊆ D.U i := by
      intro x hx
      have hh := hMU hx
      change x ∈ reflect (D.p i) (D.U i) at hh
      rwa [plus_symm hD i] at hh
    apply Subset.antisymm (union_subset hMU hMRU)
    have hsubset : range (A.plus i) ⊆ M ∪ reflect (D.p i) M := by
      rintro x ⟨n,rfl⟩
      have ht := hT (show pointAt A B (.inr (i,n)) (σ (pointVar (.inr (i,n)))) ∈ T from ⟨.inr (i,n),rfl⟩)
      cases hchoice : σ (pointVar (.inr (i,n))) with
      | false => exact Or.inr (by simpa [pointAt,hchoice,reflect] using ht)
      | true => exact Or.inl (by simpa [pointAt,hchoice] using ht)
    exact (A.plus_dense i).trans (closure_minimal hsubset (hclM.union (reflect_closed _ hclM)))
  · intro j
    refine ⟨hq0 j,?_⟩
    have hIM := (hS.includeI j).trans hSinc
    have hIR : D.I j ⊆ reflect (D.q j) M := by
      intro x hx
      have hx' : x ∈ reflect (D.q j) (D.I j) := by rwa [minus_symm hD j]
      exact hIM hx'
    apply Subset.antisymm ?_ (subset_inter hIM hIR)
    intro x hx
    let z := x-D.q j
    have he (n : ℕ) : ⟪z,A.minusDual j n⟫ ≤ 1 := by
      let v := normalAt A (j,n) (σ (planeVar (j,n)))
      have ht : T ⊆ half (D.q j) v := selected_plane hσ (j,n)
      have hh : M ⊆ half (D.q j) v :=
        closure_minimal (convexHull_min ht (half_convex _ _)) (half_closed _ _)
      have h1 := hh hx.1
      have h2 := hh hx.2
      change ⟪v,x-D.q j⟫ ≤ 1 at h1
      change ⟪v,D.q j+D.q j-x-D.q j⟫ ≤ 1 at h2
      rw [show D.q j+D.q j-x-D.q j= -(x-D.q j) by abel] at h2
      cases hv : σ (planeVar (P := P) (j,n)) with
      | false =>
        dsimp [v,normalAt] at h2
        rw [hv] at h2
        simp only [Bool.false_eq_true,if_false,inner_neg_left,inner_neg_right,neg_neg] at h2
        simpa [z,real_inner_comm] using h2
      | true =>
        dsimp [v,normalAt] at h1
        rw [hv] at h1
        simpa [z,real_inner_comm] using h1
    have hsample : range (A.minusDual j) ⊆ {v:E | ⟪z,v⟫ ≤ 1} := by
      rintro v ⟨n,rfl⟩
      exact he n
    have hclosed : IsClosed {v:E | ⟪z,v⟫ ≤ 1} :=
      isClosed_le (continuous_const.inner continuous_id) continuous_const
    have hzext : z ∈ polar ((dual D j).extremePoints ℝ) :=
      fun v hv => closure_minimal hsample hclosed (A.dual_dense j hv)
    have hDgen := closed_hull_extreme (dual_compact hD j) (polar_convex _) ⟨0,polar_zero _⟩
    have hzD : z ∈ polar (dual D j) := by
      rw [← hDgen,polar_clhull]
      exact hzext
    have hbip := polar_bipolar (shift_convex (D.q j) (minus_convex hD j))
      (shift_closed _ (compact_minus hD j).isClosed)
      (interior_subset (shift_zero_interior (minus_interior hD j)))
    change z ∈ polar (polar (shift (D.q j) (D.I j))) at hzD
    rw [hbip] at hzD
    change x-D.q j+D.q j ∈ D.I j at hzD
    simpa using hzD

theorem reconstruct_necessary {D : Data E P Q} (A : Samples D)
    {S : Set E} (B : Mand S) {H M : Set E}
    (hM : Realizes D M) (hS : S ⊆ M) (hH : M ⊆ H) :
    ∃ σ, Valid A B H σ :=
  reconstruct_necessary_weak A B (realizes_weak hM) hS hH

theorem reconstruct_sufficient {D : Data E P Q} (hD : Consistent D) (A : Samples D)
    {S : Set E} (hS : SeedOK D S) (B : Mand S) {H : Set E} (hcH : Convex ℝ H) (hclH : IsClosed H)
    {σ : Var P Q → Bool} (hσ : Valid A B H σ) :
    ∃ M, Realizes D M ∧ S ⊆ M ∧ M ⊆ H := by
  obtain ⟨M,hM,hs,hh⟩ := reconstruct_sufficient_weak hD A (seed_weak hS) B hcH hclH hσ
  exact ⟨M,weak_strict hM hS hs,hs,hh⟩

theorem binary_realization_weak {D : Data E P Q} (hD : Consistent D) (A : Samples D)
    {S : Set E} (hS : WeakSeedOK D S) (B : Mand S) {H : Set E} (hcH : Convex ℝ H) (hclH : IsClosed H) :
    (∃ M, WeakRealizes D M ∧ S ⊆ M ∧ M ⊆ H) ↔
    ∀ F : Finset (Bad A B H), ∃ σ, ∀ k ∈ F, ClauseSat σ k := by
  rw [← finite_test A B H]
  constructor
  · rintro ⟨M,hM,hs,hh⟩
    exact reconstruct_necessary_weak A B hM hs hh
  · rintro ⟨σ,hσ⟩
    exact reconstruct_sufficient_weak hD A hS B hcH hclH hσ

/-- Fixed-seed realization, with optional probes encoded in S and H. -/
theorem binary_realization {D : Data E P Q} (hD : Consistent D) (A : Samples D)
    {S : Set E} (hS : SeedOK D S) (B : Mand S) {H : Set E} (hcH : Convex ℝ H) (hclH : IsClosed H) :
    (∃ M, Realizes D M ∧ S ⊆ M ∧ M ⊆ H) ↔
    ∀ F : Finset (Bad A B H), ∃ σ, ∀ k ∈ F, ClauseSat σ k := by
  rw [← finite_test A B H]
  constructor
  · rintro ⟨M,hM,hs,hh⟩
    exact reconstruct_necessary A B hM hs hh
  · rintro ⟨σ,hσ⟩
    exact reconstruct_sufficient hD A hS B hcH hclH hσ

end SOJ
