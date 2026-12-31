import Probe
import DenseSep
open Set
open scoped RealInnerProductSpace
namespace SOJ
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {P Q : Type*} [Finite P] [Finite Q]

def affineHalf (q : E×ℝ) : Set E := {x | ⟪q.1,x⟫ ≤ q.2}

theorem affineHalf_closed (q : E×ℝ) : IsClosed (affineHalf q) :=
  isClosed_le (continuous_const.inner continuous_id) continuous_const

theorem affineHalf_convex (q : E×ℝ) : Convex ℝ (affineHalf q) := by
  intro x hx y hy a b ha hb hab
  change ⟪q.1,x⟫ ≤ q.2 at hx
  change ⟪q.1,y⟫ ≤ q.2 at hy
  change ⟪q.1,a • x+b • y⟫ ≤ q.2
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  calc
    _ ≤ a*q.2+b*q.2 := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = _ := by nlinarith [congrArg (fun t=> t*q.2) hab]

/-- A separating affine halfspace may be selected from any fixed dense
countable sequence of Euclidean affine parameters. -/
theorem probe_separation (pars : ℕ→E×ℝ) (hd : DenseRange pars) {K : Set E} (hK : Body K)
    {x : E} (hx : x ∉ K) : ∃ k, K ⊆ affineHalf (pars k) ∧ x ∉ affineHalf (pars k) := by
  obtain ⟨f,c,hf,hx'⟩ := geometric_hahn_banach_closed_point hK.convex hK.compact.isClosed hx
  let v : E := (InnerProductSpace.toDual ℝ E).symm f
  let F : (E×ℝ) → E → ℝ := fun q y => ⟪q.1,y⟫-q.2
  have hc : Continuous (fun p : (E×ℝ) × E => F p.1 p.2) := by
    dsimp [F]; fun_prop
  have he (y : E) : F (v,c) y = f y-c := by simp [F,v,InnerProductSpace.toDual_symm_apply]
  have hx0 : 0 < F (v,c) x := by rw [he]; linarith
  have hs : ∀ y ∈ K, F (v,c) y < 0 := by intro y hy; rw [he]; linarith [hf y hy]
  obtain ⟨q,⟨k,rfl⟩,hq,hy⟩ := dense_sep hK.compact hd F hc x (v,c) hx0 hs
  refine ⟨k,?_,?_⟩
  · intro y h
    change ⟪(pars k).1,y⟫ ≤ (pars k).2
    have := hy y h
    dsimp [F] at this
    linarith
  · change ¬⟪(pars k).1,x⟫ ≤ (pars k).2
    dsimp [F] at hq
    linarith

theorem dense_in_difference (center : ℕ→E) (hd : DenseRange center)
    {K L : Set E} (hK : Body K) (hL : IsClosed L) (hn : ¬K ⊆ L) :
    ∃ n, center n ∈ interior K ∧ center n ∉ L := by
  have hne : (interior K ∩ Lᶜ).Nonempty := by
    by_contra hb
    have hsub : interior K ⊆ L := by
      intro x hx
      by_contra h
      exact hb ⟨x,hx,h⟩
    have hkcl := hK.convex.closure_interior_eq_closure_of_nonempty_interior hK.full
    rw [hK.compact.isClosed.closure_eq] at hkcl
    exact hn (hkcl ▸ closure_minimal hsub hL)
  obtain ⟨n,hn'⟩ := hd.exists_mem_open (isOpen_interior.inter hL.isOpen_compl) hne
  exact ⟨n,hn'.1,hn'.2⟩

/-- Countable uniqueness test, with arbitrary fixed dense point and
affine-parameter sequences (in real coordinates one can choose rational ones). -/
theorem unique_test {D : Data E P Q} (hD : Consistent D) (A : Samples D)
    (center : ℕ→E) (hd : DenseRange center) (pars : ℕ→E×ℝ) (hp : DenseRange pars) :
    (∃! M, Realizes D M) ↔
    ¬ ∃ n k : ℕ, center n ∉ affineHalf (pars k) ∧
      MemberTest A center (center n) ∧ OuterTest A center (affineHalf (pars k)) := by
  constructor
  · rintro ⟨K,hK,hu⟩ ⟨n,k,hout,hm,ho⟩
    obtain ⟨M,hM,hn⟩ := (member_exact hD A center hd _).mp hm
    obtain ⟨N,hN,hNH⟩ := (outer_exact hD A center hd _ (affineHalf_convex _) (affineHalf_closed _)).mp ho
    have he : M=N := (hu M hM).trans (hu N hN).symm
    rw [he] at hn
    exact hout (hNH hn)
  · intro h
    obtain ⟨K,hK⟩ := hD
    have hD : Consistent D := ⟨K,hK⟩
    refine ⟨K,hK,?_⟩
    intro N hN
    by_contra hne
    have hsep {M L : Set E} (hM : Realizes D M) (hL : Realizes D L) (hnot : ¬M ⊆ L) : False := by
      obtain ⟨n,hn,hnL⟩ := dense_in_difference center hd hM.1 hL.1.compact.isClosed hnot
      obtain ⟨k,hLH,hnH⟩ := probe_separation pars hp hL.1 hnL
      exact h ⟨n,k,hnH,(member_exact hD A center hd _).mpr ⟨M,hM,interior_subset hn⟩,
        (outer_exact hD A center hd _ (affineHalf_convex _) (affineHalf_closed _)).mpr ⟨L,hL,hLH⟩⟩
    by_cases hsub : N ⊆ K
    · exact hsep hK hN (fun hs=>hne (Subset.antisymm hsub hs))
    · exact hsep hN hK hsub

/-- The union of solution bodies is exactly the successful membership test. -/
theorem union_test {D : Data E P Q} (hD : Consistent D) (A : Samples D)
    (center : ℕ→E) (hd : DenseRange center) :
    {x | ∃ M, Realizes D M ∧ x ∈ M} = {x | MemberTest A center x} := by
  ext x
  exact (member_exact hD A center hd x).symm

/-- The complement of their intersection is the union of complements of
successful countable halfspace probes. -/
theorem intersection_test {D : Data E P Q} (hD : Consistent D) (A : Samples D)
    (center : ℕ→E) (hd : DenseRange center) (pars : ℕ→E×ℝ) (hp : DenseRange pars) :
    {x | ¬ ∀ M, Realizes D M → x ∈ M} =
      {x | ∃ k, OuterTest A center (affineHalf (pars k)) ∧ x ∉ affineHalf (pars k)} := by
  classical
  ext x
  constructor
  · intro hx
    change ¬∀ M, Realizes D M → x ∈ M at hx
    push Not at hx
    obtain ⟨M,hM,hxM⟩ := hx
    obtain ⟨k,hMH,hxH⟩ := probe_separation pars hp hM.1 hxM
    exact ⟨k,(outer_exact hD A center hd _ (affineHalf_convex _) (affineHalf_closed _)).mpr ⟨M,hM,hMH⟩,hxH⟩
  · rintro ⟨k,hk,hx⟩ hh
    obtain ⟨M,hM,hMH⟩ := (outer_exact hD A center hd _ (affineHalf_convex _) (affineHalf_closed _)).mp hk
    exact hx (hMH (hh M hM))

/-- Existence of all choices needed for the data-only criterion, including
the two dense countable probe sequences, under exactly the consistency assumption. -/
theorem criterion_available {D : Data E P Q} (hD : Consistent D) :
    ∃ (A : Samples D) (center : ℕ→E) (pars : ℕ→E×ℝ), DenseRange center ∧ DenseRange pars ∧
      ((∃! M, Realizes D M) ↔ ¬ ∃ n k : ℕ, center n ∉ affineHalf (pars k) ∧
        MemberTest A center (center n) ∧ OuterTest A center (affineHalf (pars k))) := by
  obtain ⟨A⟩ := samples_exist hD
  obtain ⟨center,hc⟩ := TopologicalSpace.exists_dense_seq E
  obtain ⟨pars,hp⟩ := TopologicalSpace.exists_dense_seq (E×ℝ)
  exact ⟨A,center,pars,hc,hp,unique_test hD A center hc pars hp⟩

end SOJ
