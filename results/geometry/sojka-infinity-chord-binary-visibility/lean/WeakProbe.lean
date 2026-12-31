import Probe
import Radial
open Set Metric
open scoped RealInnerProductSpace
namespace SOJ
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {P Q : Type*} [Finite P] [Finite Q]

/-- Same countable seed family without the optional plus-site neighborhoods.
The unused plus-radius indices may simply be set to zero. -/
def weakCore (D : Data E P Q) (center : ℕ→E) (Z : Set E) (i : SeedIndex P Q) : Set E :=
  ((closedBall (center i.1) (radius i.2.1) ∪
    (⋃ k, closedBall (D.q k) (radius (i.2.2.2 k)))) ∪ (⋃ j, D.I j)) ∪ Z

theorem weakCore_nonempty (D : Data E P Q) (center : ℕ→E) (Z : Set E) (i : SeedIndex P Q) :
    (weakCore D center Z i).Nonempty :=
  ⟨center i.1,Or.inl (Or.inl (Or.inl (mem_closedBall_self (radius_pos _).le)))⟩

theorem weakCore_Z {D : Data E P Q} (center : ℕ→E) (Z : Set E) (i : SeedIndex P Q) :
    Z ⊆ weakCore D center Z i := fun _ hx=>Or.inr hx

theorem weakCore_ok {D : Data E P Q} (hD : Consistent D) (center : ℕ→E) {Z : Set E} (hZ : IsCompact Z)
    (i : SeedIndex P Q) : WeakSeedOK D (weakCore D center Z i) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact (((isCompact_closedBall _ _).union
        (isCompact_iUnion (fun k : Q =>isCompact_closedBall (D.q k) _))).union
        (isCompact_iUnion (compact_minus hD))).union hZ
  · have hs : closedBall (center i.1) (radius i.2.1) ⊆ weakCore D center Z i :=
      fun x hx=>Or.inl (Or.inl (Or.inl hx))
    exact ⟨center i.1,interior_mono hs (ball_subset_interior_closedBall (mem_ball_self (radius_pos _)))⟩
  · intro j
    have hs : closedBall (D.q j) (radius (i.2.2.2 j)) ⊆ weakCore D center Z i :=
      fun x hx=>Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j,hx⟩)))
    exact interior_mono hs (ball_subset_interior_closedBall (mem_ball_self (radius_pos _)))
  · intro j x hx
    exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j,hx⟩))

theorem some_weakCore_inside {D : Data E P Q} {M : Set E} (hM : WeakRealizes D M)
    (center : ℕ→E) (hd : DenseRange center) {Z : Set E} (hZ : Z ⊆ M) :
    ∃ i : SeedIndex P Q, weakCore D center Z i ⊆ M := by
  classical
  rcases hM with ⟨hBody,hp,hq⟩
  obtain ⟨c,hc⟩ := hd.exists_mem_open isOpen_interior hBody.full
  obtain ⟨n,hn⟩ := radius_inside hc
  choose s hs using fun j : Q=>radius_inside (hq j).1
  refine ⟨(c,n,fun _=>0,s),?_⟩
  intro x hx
  rcases hx with ((hx|hx)|hx)|hx
  · exact hn hx
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact hs j hj
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    rw [← (hq j).2] at hj
    exact hj.1
  · exact hZ hx

noncomputable def weakCoreSample (D : Data E P Q) (center : ℕ→E) (Z : Set E) (i : SeedIndex P Q) :
    Mand (weakCore D center Z i) :=
  Classical.choice (mand_exist (weakCore_nonempty D center Z i))

def WeakTest {D : Data E P Q} (A : Samples D) (center : ℕ→E) (Z H : Set E) : Prop :=
  ∃ i : SeedIndex P Q,
    ∀ F : Finset (Bad A (weakCoreSample D center Z i) H), ∃ σ, ∀ k ∈ F, ClauseSat σ k

theorem weak_test_exact {D : Data E P Q} (hD : Consistent D) (A : Samples D) (center : ℕ→E)
    (hd : DenseRange center) {Z H : Set E} (hZ : IsCompact Z) (hcH : Convex ℝ H) (hclH : IsClosed H) :
    WeakTest A center Z H ↔ ∃ M, WeakRealizes D M ∧ Z ⊆ M ∧ M ⊆ H := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨M,hM,hcore,hH⟩ := (binary_realization_weak hD A (weakCore_ok hD center hZ i)
      (weakCoreSample D center Z i) hcH hclH).mpr hi
    exact ⟨M,hM,(weakCore_Z center Z i).trans hcore,hH⟩
  · rintro ⟨M,hM,hZM,hH⟩
    obtain ⟨i,hi⟩ := some_weakCore_inside hM center hd hZM
    exact ⟨i,(binary_realization_weak hD A (weakCore_ok hD center hZ i)
      (weakCoreSample D center Z i) hcH hclH).mp ⟨M,hM,hi,hH⟩⟩

def WeakMemberTest {D : Data E P Q} (A : Samples D) (center : ℕ→E) (x : E) : Prop :=
  WeakTest A center {x} univ

def WeakOuterTest {D : Data E P Q} (A : Samples D) (center : ℕ→E) (H : Set E) : Prop :=
  WeakTest A center ∅ H

theorem weak_member_exact {D : Data E P Q} (hD : Consistent D) (A : Samples D) (center : ℕ→E)
    (hd : DenseRange center) (x : E) :
    WeakMemberTest A center x ↔ ∃ M, WeakRealizes D M ∧ x ∈ M := by
  unfold WeakMemberTest
  rw [weak_test_exact hD A center hd isCompact_singleton convex_univ isClosed_univ]
  simp

theorem weak_outer_exact {D : Data E P Q} (hD : Consistent D) (A : Samples D) (center : ℕ→E)
    (hd : DenseRange center) (H : Set E) (hc : Convex ℝ H) (hcl : IsClosed H) :
    WeakOuterTest A center H ↔ ∃ M, WeakRealizes D M ∧ M ⊆ H := by
  unfold WeakOuterTest
  rw [weak_test_exact hD A center hd isCompact_empty hc hcl]
  simp

/-- Literal radial family permitting boundary plus sites but not exterior
ones; equality of the symmetrized data enforces site membership. -/
def WeakRadialRealizes (p : P→E) (q : Q→E) (K M : Set E) : Prop :=
  Body M ∧ (∀ i, p i ∈ M ∧ ∀ u:E, ‖u‖=1 → rhoPlus K (p i) u = rhoPlus M (p i) u) ∧
  (∀ j, q j ∈ interior M ∧ ∀ u:E, ‖u‖=1 → rhoMinus K (q j) u = rhoMinus M (q j) u)

theorem weak_source_bridge (p : P→E) (q : Q→E) {K M : Set E} (hK : Body K)
    (hp : ∀ i, p i ∈ interior K) (hq : ∀ j, q j ∈ interior K) :
    WeakRealizes (measured p q K) M ↔ WeakRadialRealizes p q K M := by
  constructor
  · rintro ⟨hM,hMp,hMq⟩
    refine ⟨hM,?_,fun j=>⟨(hMq j).1,(minus_data_iff hK hM (interior_subset (hq j)) (interior_subset (hMq j).1)).mp (hMq j).2.symm⟩⟩
    intro i
    have he : M∪reflect (p i) M=K∪reflect (p i) K := hMp i
    have hpU : p i∈K∪reflect (p i) K := Or.inl (interior_subset (hp i))
    rw [← he] at hpU
    have hpM : p i∈M := hpU.elim id (by intro h; simpa [reflect] using h)
    exact ⟨hpM,(plus_data_iff hK hM (interior_subset (hp i)) hpM).mp he.symm⟩
  · rintro ⟨hM,hMp,hMq⟩
    exact ⟨hM,fun i=>((plus_data_iff hK hM (interior_subset (hp i)) (hMp i).1).mpr (hMp i).2).symm,
      fun j=>⟨(hMq j).1,((minus_data_iff hK hM (interior_subset (hq j)) (interior_subset (hMq j).1)).mpr (hMq j).2).symm⟩⟩

end SOJ
