import RadiusEnergy

namespace OSP.Erdos827
noncomputable section
variable {n : ℕ}

theorem mem_energy_of_pair (p : Fin n → Point) (A B : Finset (Fin n))
    (ca : A.card=3) (cb : B.card=3) (dis : Disjoint A B)
    (hr : actualRadiusSq p A=actualRadiusSq p B) : ({A,B} : Edges (Fin n)) ∈ disjointCollisionPairs p := by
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
  exact Finset.mem_image.mpr ⟨x,hx,by rw [hA,hB]⟩

theorem mem_energy_iff (p : Fin n → Point) (S : Edges (Fin n)) :
    S∈disjointCollisionPairs p ↔
      ∃ A B : Finset (Fin n), A.card=3 ∧ B.card=3 ∧ Disjoint A B ∧
        actualRadiusSq p A=actualRadiusSq p B ∧ S={A,B} := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hxi,hxr⟩ := tuple_collision hx
    have a : x 0 ≠ x 1 := hxi.ne (by decide)
    have b : x 0 ≠ x 2 := hxi.ne (by decide)
    have c : x 1 ≠ x 2 := hxi.ne (by decide)
    have d : x 3 ≠ x 4 := hxi.ne (by decide)
    have e : x 3 ≠ x 5 := hxi.ne (by decide)
    have f : x 4 ≠ x 5 := hxi.ne (by decide)
    refine ⟨{x 0,x 1,x 2},{x 3,x 4,x 5},by simp [Finset.card_insert_of_notMem,a,b,c],
      by simp [Finset.card_insert_of_notMem,d,e,f],?_,hxr,rfl⟩
    apply Finset.disjoint_left.mpr
    intro y hA hB
    simp only [Finset.mem_insert,Finset.mem_singleton] at hA hB
    rcases hA with rfl|rfl|rfl <;> rcases hB with H|H|H
    all_goals exact hxi.ne (by decide) H
  · rintro ⟨A,B,hA,hB,hD,hR,rfl⟩
    exact mem_energy_of_pair p A B hA hB hD hR

#print axioms mem_energy_iff
end
end OSP.Erdos827
