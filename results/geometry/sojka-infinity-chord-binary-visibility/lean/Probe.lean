import Reconstruct
open Set Metric
open scoped RealInnerProductSpace
namespace SOJ
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {P Q : Type*} [Finite P] [Finite Q]

noncomputable def radius (n : ℕ) : ℝ := 1/((n:ℝ)+1)
theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

/-- Countable seed index: a center from a fixed countable dense sequence,
an auxiliary radius, and one radius at each of the finitely many sites. -/
abbrev SeedIndex (P Q : Type*) := ℕ × ℕ × (P→ℕ) × (Q→ℕ)
instance : Countable (SeedIndex P Q) := inferInstance

def core (D : Data E P Q) (center : ℕ → E) (Z : Set E) (i : SeedIndex P Q) : Set E :=
  (((closedBall (center i.1) (radius i.2.1) ∪
    (⋃ k, closedBall (D.p k) (radius (i.2.2.1 k)))) ∪
    (⋃ k, closedBall (D.q k) (radius (i.2.2.2 k)))) ∪
    (⋃ j, D.I j)) ∪ Z

theorem core_ball {D : Data E P Q} (center : ℕ→E) (Z : Set E) (i : SeedIndex P Q) :
    closedBall (center i.1) (radius i.2.1) ⊆ core D center Z i :=
  fun _ hx=>Or.inl (Or.inl (Or.inl (Or.inl hx)))

theorem core_plus {D : Data E P Q} (center : ℕ→E) (Z : Set E) (i : SeedIndex P Q) (k : P) :
    closedBall (D.p k) (radius (i.2.2.1 k)) ⊆ core D center Z i :=
  fun _ hx=>Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨k,hx⟩))))

theorem core_minus {D : Data E P Q} (center : ℕ→E) (Z : Set E) (i : SeedIndex P Q) (k : Q) :
    closedBall (D.q k) (radius (i.2.2.2 k)) ⊆ core D center Z i :=
  fun _ hx=>Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨k,hx⟩)))

theorem core_I {D : Data E P Q} (center : ℕ→E) (Z : Set E) (i : SeedIndex P Q) (k : Q) :
    D.I k ⊆ core D center Z i :=
  fun _ hx=>Or.inl (Or.inr (mem_iUnion.mpr ⟨k,hx⟩))

theorem core_Z {D : Data E P Q} (center : ℕ→E) (Z : Set E) (i : SeedIndex P Q) :
    Z ⊆ core D center Z i := fun _ hx=>Or.inr hx

theorem core_nonempty (D : Data E P Q) (center : ℕ→E) (Z : Set E) (i : SeedIndex P Q) :
    (core D center Z i).Nonempty :=
  ⟨center i.1,core_ball center Z i (mem_closedBall_self (radius_pos i.2.1).le)⟩

theorem core_ok {D : Data E P Q} (hD : Consistent D) (center : ℕ→E) {Z : Set E} (hZ : IsCompact Z)
    (i : SeedIndex P Q) : SeedOK D (core D center Z i) := by
  refine ⟨?_,?_,?_,?_,fun j=>core_I center Z i j⟩
  · exact ((((isCompact_closedBall _ _).union
        (isCompact_iUnion (fun k : P =>isCompact_closedBall (D.p k) _))).union
        (isCompact_iUnion (fun k : Q =>isCompact_closedBall (D.q k) _))).union
        (isCompact_iUnion (compact_minus hD))).union hZ
  · exact ⟨center i.1,interior_mono (core_ball center Z i) (ball_subset_interior_closedBall (mem_ball_self (radius_pos _)))⟩
  · intro k
    exact interior_mono (core_plus center Z i k) (ball_subset_interior_closedBall (mem_ball_self (radius_pos _)))
  · intro k
    exact interior_mono (core_minus center Z i k) (ball_subset_interior_closedBall (mem_ball_self (radius_pos _)))

theorem radius_inside {M : Set E} {x : E} (hx : x ∈ interior M) :
    ∃ n : ℕ, closedBall x (radius n) ⊆ M := by
  obtain ⟨r,hr,hbr⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hr
  exact ⟨n,(closedBall_subset_ball (show radius n < r from hn)).trans hbr⟩

theorem some_core_inside {D : Data E P Q} {M : Set E} (hM : Realizes D M)
    (center : ℕ→E) (hd : DenseRange center) {Z : Set E} (hZ : Z ⊆ M) :
    ∃ i : SeedIndex P Q, core D center Z i ⊆ M := by
  classical
  rcases hM with ⟨hBody,hp,hq⟩
  obtain ⟨c,hc⟩ := hd.exists_mem_open isOpen_interior hBody.full
  obtain ⟨n,hn⟩ := radius_inside hc
  choose r hr using fun i : P => radius_inside (hp i).1
  choose s hs using fun j : Q => radius_inside (hq j).1
  refine ⟨(c,n,r,s),?_⟩
  intro x hx
  rcases hx with (((hx|hx)|hx)|hx)|hx
  · exact hn hx
  · obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    exact hr k hk
  · obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    exact hs k hk
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    rw [← (hq j).2] at hj
    exact hj.1
  · exact hZ hx

noncomputable def coreSample (D : Data E P Q) (center : ℕ→E) (Z : Set E) (i : SeedIndex P Q) :
    Mand (core D center Z i) :=
  Classical.choice (mand_exist (core_nonempty D center Z i))

/-- The actual existence test is a countable union, over seed indices, of
finite-subsystem satisfiability conditions. No existential search over arbitrary
bodies or choice of mandatory sequence appears in the test. -/
def Test {D : Data E P Q} (A : Samples D) (center : ℕ→E) (Z H : Set E) : Prop :=
  ∃ i : SeedIndex P Q,
    ∀ F : Finset (Bad A (coreSample D center Z i) H), ∃ σ, ∀ k ∈ F, ClauseSat σ k

theorem test_exact {D : Data E P Q} (hD : Consistent D) (A : Samples D) (center : ℕ→E)
    (hd : DenseRange center) {Z H : Set E} (hZ : IsCompact Z) (hcH : Convex ℝ H) (hclH : IsClosed H) :
    Test A center Z H ↔ ∃ M, Realizes D M ∧ Z ⊆ M ∧ M ⊆ H := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨M,hM,hcore,hH⟩ := (binary_realization hD A (core_ok hD center hZ i)
      (coreSample D center Z i) hcH hclH).mpr hi
    exact ⟨M,hM,(core_Z center Z i).trans hcore,hH⟩
  · rintro ⟨M,hM,hZM,hH⟩
    obtain ⟨i,hi⟩ := some_core_inside hM center hd hZM
    exact ⟨i,(binary_realization hD A (core_ok hD center hZ i)
      (coreSample D center Z i) hcH hclH).mp ⟨M,hM,hi,hH⟩⟩

def MemberTest {D : Data E P Q} (A : Samples D) (center : ℕ→E) (x : E) : Prop :=
  Test A center {x} univ

def OuterTest {D : Data E P Q} (A : Samples D) (center : ℕ→E) (H : Set E) : Prop :=
  Test A center ∅ H

theorem member_exact {D : Data E P Q} (hD : Consistent D) (A : Samples D) (center : ℕ→E)
    (hd : DenseRange center) (x : E) :
    MemberTest A center x ↔ ∃ M, Realizes D M ∧ x ∈ M := by
  unfold MemberTest
  rw [test_exact hD A center hd isCompact_singleton convex_univ isClosed_univ]
  simp

theorem outer_exact {D : Data E P Q} (hD : Consistent D) (A : Samples D) (center : ℕ→E)
    (hd : DenseRange center) (H : Set E) (hc : Convex ℝ H) (hcl : IsClosed H) :
    OuterTest A center H ↔ ∃ M, Realizes D M ∧ M ⊆ H := by
  unfold OuterTest
  rw [test_exact hD A center hd isCompact_empty hc hcl]
  simp

end SOJ
