import CycleStock

import Mathlib.Data.Fintype.EquivFin
open scoped BigOperators
namespace OSP.Erdos827
noncomputable section
variable {n : ℕ}

def collisionTuples (p : Fin n → Point) : Finset (Fin 6 → Fin n) := by
  classical
  exact (Finset.univ : Finset (Fin 6 → Fin n)).filter (hasDisjointRadiusCollision (actualRadiusSq p))

theorem tuple_collision {p : Fin n → Point} {x} (h : x ∈ collisionTuples p) :
    hasDisjointRadiusCollision (actualRadiusSq p) x := by
  classical
  simpa [collisionTuples] using h

def sixEdges (p : Fin n → Point) :=
  (collisionTuples p).image roleUnion

theorem sixEdges_card (p : Fin n → Point) :
    ∀ e ∈ sixEdges p, e.card=6 := by
  intro e he
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
  have hi := (tuple_collision hx).1
  unfold roleUnion
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ,Fintype.card_fin]

theorem sixEdges_codeg (p : Fin n → Point)
    (inj : Function.Injective p)
    (noncol : ∀ i j k, i≠j → i≠k → j≠k → detTriangle (p i) (p j) (p k) ≠0)
    (noFour : ∀ (c : Point) (r : ℝ),
      (Finset.univ.filter (fun z : Fin n => squareDist c (p z) = r)).card≤3)
    (B : Finset (Fin n)) (hB : B.card<6) :
    (edgesThrough (sixEdges p) B).card≤6^B.card*2*n^(5-B.card) := by
  classical
  let T := (collisionTuples p).filter (fun z => B ⊆ roleUnion z)
  have s : edgesThrough (sixEdges p) B ⊆ T.image roleUnion := by
    intro e he
    obtain ⟨hm,hsub⟩ := Finset.mem_filter.mp he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hsub⟩,rfl⟩
  exact ((Finset.card_le_card s).trans Finset.card_image_le).trans
    (anchored_tuples p inj noncol noFour T
      (fun _ hx => tuple_collision (Finset.mem_filter.mp hx).1)
      B hB (fun _ hx => (Finset.mem_filter.mp hx).2))

def disjointCollisionPairs (p : Fin n → Point) :=
  (collisionTuples p).image (fun x => ({ {x 0,x 1,x 2}, {x 3,x 4,x 5} } :
    Finset (Finset (Fin n))))

theorem energy_majorizes_six_edges (p : Fin n → Point) :
    (sixEdges p).card ≤ (disjointCollisionPairs p).card := by
  classical
  have funion (x : Fin 6 → Fin n) :
      roleUnion x = ({ {x 0,x 1,x 2}, {x 3,x 4,x 5} } :
        Finset (Finset (Fin n))).biUnion id := by
    ext v
    simp only [roleUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,id_eq]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i
      · exact ⟨{x 0,x 1,x 2},Or.inl rfl,by simp [Fin.ext_iff]⟩
      · exact ⟨{x 0,x 1,x 2},Or.inl rfl,by simp [Fin.ext_iff]⟩
      · exact ⟨{x 0,x 1,x 2},Or.inl rfl,by simp [Fin.ext_iff]⟩
      · exact ⟨{x 3,x 4,x 5},Or.inr rfl,by simp [Fin.ext_iff]⟩
      · exact ⟨{x 3,x 4,x 5},Or.inr rfl,by simp [Fin.ext_iff]⟩
      · exact ⟨{x 3,x 4,x 5},Or.inr rfl,by simp [Fin.ext_iff]⟩
    · rintro ⟨_,rfl|rfl,hm⟩
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hm
        rcases hm with h|h|h
        · exact ⟨0,h.symm⟩
        · exact ⟨1,h.symm⟩
        · exact ⟨2,h.symm⟩
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hm
        rcases hm with h|h|h
        · exact ⟨3,h.symm⟩
        · exact ⟨4,h.symm⟩
        · exact ⟨5,h.symm⟩
  have hs : sixEdges p ⊆ (disjointCollisionPairs p).image (fun A => A.biUnion id) := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨x,hx,rfl⟩,(funion x).symm⟩
  exact (Finset.card_le_card hs).trans Finset.card_image_le

#print axioms sixEdges_codeg
#print axioms energy_majorizes_six_edges
end
end OSP.Erdos827

namespace OSP.Erdos827
noncomputable section
variable {n : ℕ}

theorem mem_sixEdges_of_disjoint_pair (p : Fin n → Point) (A B : Finset (Fin n))
    (ca : A.card=3) (cb : B.card=3) (dis : Disjoint A B)
    (hr : actualRadiusSq p A=actualRadiusSq p B) : A∪B ∈ sixEdges p := by
  classical
  let ea := (Finset.equivFinOfCardEq ca).symm
  let eb := (Finset.equivFinOfCardEq cb).symm
  let f (i : Fin 3) := (ea i).val
  let g (i : Fin 3) := (eb i).val
  let x : Fin 6 → Fin n := Fin.addCases (motive := fun _ => Fin n) f g
  have hf : ∀ i, f i ∈ A := fun i => (ea i).property
  have hg : ∀ i, g i ∈ B := fun i => (eb i).property
  have jF : Function.Injective f := fun _ _ h => ea.injective (Subtype.ext h)
  have jG : Function.Injective g := fun _ _ h => eb.injective (Subtype.ext h)
  have hrx : ∀ i∈A∪B, ∃ j : Fin 6, x j=i := by
    intro i hi
    rcases Finset.mem_union.mp hi with h|h
    · refine ⟨Fin.castAdd 3 (ea.symm ⟨i,h⟩),?_⟩
      change Fin.addCases (motive := fun _ => Fin n) f g (Fin.castAdd 3 _) = _
      simp [f]
    · refine ⟨Fin.natAdd 3 (eb.symm ⟨i,h⟩),?_⟩
      change Fin.addCases (motive := fun _ => Fin n) f g (Fin.natAdd 3 _) = _
      rw [Fin.addCases_right]
      simp [g]
  have hA : ({x 0,x 1,x 2}:Finset (Fin n))=A := by
    ext i
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (rfl|rfl|rfl)
      · exact hf 0
      · exact hf 1
      · exact hf 2
    · intro h
      obtain ⟨j,hj⟩ : ∃ j : Fin 3, f j=i := ⟨ea.symm ⟨i,h⟩,by simp [f]⟩
      fin_cases j
      · exact Or.inl hj.symm
      · exact Or.inr (Or.inl hj.symm)
      · exact Or.inr (Or.inr hj.symm)
  have hB : ({x 3,x 4,x 5}:Finset (Fin n))=B := by
    ext i
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (rfl|rfl|rfl)
      · exact hg 0
      · exact hg 1
      · exact hg 2
    · intro h
      obtain ⟨j,hj⟩ : ∃ j : Fin 3, g j=i := ⟨eb.symm ⟨i,h⟩,by simp [g]⟩
      fin_cases j
      · exact Or.inl hj.symm
      · exact Or.inr (Or.inl hj.symm)
      · exact Or.inr (Or.inr hj.symm)
  have hu (i : Fin 6) : x i ∈ A∪B := by
    refine Fin.addCases (m:=3) (n:=3) (fun j => ?_) (fun j => ?_) i
    · change Fin.addCases (motive := fun _ => Fin n) f g (Fin.castAdd 3 j) ∈ A∪B
      rw [Fin.addCases_left]; exact Finset.mem_union_left _ (hf j)
    · change Fin.addCases (motive := fun _ => Fin n) f g (Fin.natAdd 3 j) ∈ A∪B
      rw [Fin.addCases_right]; exact Finset.mem_union_right _ (hg j)
  have ji : Function.Injective x := by
    intro i j
    refine Fin.addCases (m:=3) (n:=3) (fun I=> ?_) (fun I=> ?_) i
    · refine Fin.addCases (m:=3) (n:=3) (fun J=> ?_) (fun J=> ?_) j
      · simp only [x,Fin.addCases_left]
        intro h
        exact congrArg (Fin.castAdd 3) (jF h)
      · simp only [x,Fin.addCases_left,Fin.addCases_right]
        intro h
        exact False.elim (Finset.disjoint_left.mp dis (hf I) (by rw [h]; exact hg J))
    · refine Fin.addCases (m:=3) (n:=3) (fun J=> ?_) (fun J=> ?_) j
      · simp only [x,Fin.addCases_left,Fin.addCases_right]
        intro h
        exact False.elim (Finset.disjoint_left.mp dis (by rw [h]; exact hf J) (hg I))
      · simp only [x,Fin.addCases_right]
        intro h
        exact congrArg (Fin.natAdd 3) (jG h)
  have hx : x∈collisionTuples p := by
    classical
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,ji,?_⟩
    rwa [hA,hB]
  refine Finset.mem_image.mpr ⟨x,hx,?_⟩
  ext v
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact hu j
  · intro h
    obtain ⟨j,rfl⟩ := hrx v h
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩

#print axioms mem_sixEdges_of_disjoint_pair
end
end OSP.Erdos827
