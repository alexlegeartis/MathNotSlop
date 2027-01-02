import Maximum
namespace Interp
noncomputable section
open Relation Finset
variable {V E ι : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq ι]
variable {G : Graph V E}
def Connected (G : Graph V E) : Prop :=
  Nonempty V ∧ ∀ x y, ReflTransGen (adjacentBy G Finset.univ) x y
/-- Classical geometry input: oriented ribbon rotation theorem, cellular
homology and intersection duality, and the cut-surface inclusion description.
The exact actual face/side data are defined in Surface.lean. See SOURCES.md
and PROOF.md for the generic derivation; no interpolation assertion is here. -/
def GeometryInput (G : Graph V E) [Nonempty E] : Prop :=
  Connected G → ∀ R : Rotation G, Nonempty (HomologyData R)
def HasTwo (R : Rotation G) : Prop :=
  ∃ A C : Circle G, Disjoint A.sites C.sites ∧ essentialD R A ∧ essentialD R C
def NonsepFamily (C : ι→Circle G) (R : Rotation G) : Prop :=
  ∀ i, ¬sepD R (C i)
variable [Nonempty E]
lemma good_circle_iff (C : ι→Circle G) (hC : Pairwise fun i j=>Disjoint (C i).sites (C j).sites)
    {R : Rotation G} (H : HomologyData R) :
    Good (circleMarks C hC) R ↔ NonsepFamily C R := by
  constructor
  · intro h i hi
    have z := (H.row_zero (C i).cyc).mpr ((H.separates (C i)).mpr hi)
    exact h i z
  · intro h i z
    apply h i
    exact (H.separates (C i)).mp ((H.row_zero (C i).cyc).mp z)
theorem family_upper [Fintype ι] (geo : GeometryInput G) (conn : Connected G)
    (C : ι→Circle G) (hC : Pairwise fun i j=>Disjoint (C i).sites (C j).sites)
    (R : Rotation G) (h : NonsepFamily C R) {k : ℕ} (hk : genusD R≤k)
    (possible : ∃ S : Rotation G,k≤genusD S) :
    ∃ S : Rotation G, NonsepFamily C S ∧ genusD S=k := by
  let H := fun U => Classical.choice (geo conn U)
  have hg := (good_circle_iff C hC (H R)).mpr h
  obtain ⟨S,hS,e⟩ := good_upper (circleMarks C hC) R hg (fun U=>(H U).rank_eq) hk possible
  exact ⟨S,(good_circle_iff C hC (H S)).mp hS,e⟩
theorem fixed_family_interval [Fintype ι] (geo : GeometryInput G) (conn : Connected G)
    (C : ι→Circle G) (hC : Pairwise fun i j=>Disjoint (C i).sites (C j).sites)
    (h : ∃ R : Rotation G,NonsepFamily C R) :
    ∃ l u : ℕ, (∃ R : Rotation G,genusD R=u) ∧ (∀ R : Rotation G,genusD R≤u) ∧
       ∀ k : ℕ, (∃ R : Rotation G,NonsepFamily C R∧genusD R=k) ↔ l≤k ∧ k≤u :=
  upper_interval h (fun R h k hk poss=>family_upper geo conn C hC R h hk poss)
theorem two_upper (geo : GeometryInput G) (conn : Connected G)
    (R : Rotation G) (h : HasTwo R) {k : ℕ} (hk : genusD R≤k)
    (possible : ∃ S : Rotation G,k≤genusD S) :
    ∃ S : Rotation G,HasTwo S ∧ genusD S=k := by
  classical
  let H := fun U => Classical.choice (geo conn U)
  obtain ⟨A,C,hd,ha,hc⟩ := h
  obtain ⟨X,Y,hXY,hX,hY⟩ := (H R).replace_pair A C ha hc hd
  let f : Bool→Circle G := fun b=>if b then Y else X
  have hf : Pairwise fun i j=>Disjoint (f i).sites (f j).sites := by
    intro i j ne
    cases i <;> cases j
    · exact (ne rfl).elim
    · exact hXY
    · exact hXY.symm
    · exact (ne rfl).elim
  have hgood : Good (circleMarks f hf) R := by
    intro i
    cases i
    · exact hX
    · exact hY
  obtain ⟨S,hS,e⟩ := good_upper (circleMarks f hf) R hgood (fun U=>(H U).rank_eq) hk possible
  refine ⟨S,⟨X,Y,hXY,(H S).row_nonzero_essential X (hS false),
    (H S).row_nonzero_essential Y (hS true)⟩,e⟩
theorem essential_interval (geo : GeometryInput G) (conn : Connected G)
    (h : ∃ R : Rotation G,HasTwo R) :
    ∃ l u : ℕ, (∃ R : Rotation G,genusD R=u) ∧ (∀ R : Rotation G,genusD R≤u) ∧
       ∀ k : ℕ, (∃ R : Rotation G,HasTwo R∧genusD R=k) ↔ l≤k ∧ k≤u :=
  upper_interval h (fun R h k hk poss=>two_upper geo conn R h hk poss)
theorem original_interpolation (geo : GeometryInput G) (conn : Connected G)
    (R S : Rotation G) (hr : HasTwo R) (hs : HasTwo S) {k : ℕ}
    (h1 : genusD R≤k) (h2 : k≤genusD S) :
    ∃ T : Rotation G,HasTwo T ∧ genusD T=k :=
  two_upper geo conn R hr h1 ⟨S,h2⟩
end
end Interp
