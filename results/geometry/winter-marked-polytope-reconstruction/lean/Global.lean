import Model
open scoped BigOperators
namespace Winter
noncomputable section

/-- Standard coordinate chart of an arbitrary 2-face: cyclic boundary labels,
    projected mark as planar origin, nonzero signed area, and actual metric. -/
def PolygonChartInput : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (p : V → Pt d) (F : Finset V), IsPoly p → TwoFace p F →
    ∃ (η : Fin F.card ≃ ↥F) (x : Fin F.card → P2) (h : ℝ),
      Function.Injective x ∧
      (∀ i, Edge p ((η i).1) ((η (finRotate _ i)).1)) ∧
      (∀ i, sq2 (x i)+h^2 = r2 (p ((η i).1))) ∧
      (∀ i j, dist2 (x i) (x j)=d2 (p ((η i).1)) (p ((η j).1))) ∧
      0 < ∑ i, det2 (x i) (x (finRotate _ i))

/-- The Cauchy--Alexandrov boundary rigidity theorem, Winter Th B.1
    (dimensions 0,1 use the edge data). It concerns unmarked distances. -/
def CauchyInput : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {d e : ℕ}
    (p : V → Pt d) (q : V → Pt e), IsPoly p → IsPoly q → SameFaces p q →
    (∀ i j, Edge p i j → d2 (p i) (p j)=d2 (q i) (q j)) →
    (∀ F, TwoFace p F → ∀ i ∈ F, ∀ j ∈ F,
      d2 (p i) (p j)=d2 (q i) (q j)) →
    ∀ i j, d2 (p i) (p j)=d2 (q i) (q j)

/-- Actual marked realizations encoded by their full Gram matrices about the mark. -/
def Realizations {V : Type} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) (A : V → ℝ) (L : V → V → ℝ) :
    Set (V → V → ℝ) :=
  {G | ∃ (d : ℕ) (p : V → Pt d), IsPoly p ∧ G=gram p ∧
    (∀ i, r2 (p i)=A i) ∧ (∀ i j, Edge p i j ↔ E i j) ∧
    ∀ i j, E i j → d2 (p i) (p j)=L i j}

def localMatrix {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (p : V → Pt d) (F : Finset V) : V → V → ℝ := by
  classical
  exact fun i j => if TwoFace p F ∧ i ∈ F ∧ j ∈ F then d2 (p i) (p j) else 0

def extendMatrix {V : Type} [DecidableEq V] {F : Finset V}
    (η : Fin F.card ≃ ↥F) (D : Fin F.card → Fin F.card → ℝ) : V → V → ℝ :=
  fun i j => if hi : i ∈ F then if hj : j ∈ F then
    D (η.symm ⟨i,hi⟩) (η.symm ⟨j,hj⟩) else 0 else 0

theorem finite_face_matrices (sab : SabitovInput) (chart : PolygonChartInput)
    {V : Type} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) (A : V → ℝ) (L : V → V → ℝ) (F : Finset V) :
    Set.Finite {D : V → V → ℝ | ∃ (d : ℕ) (p : V → Pt d),
      IsPoly p ∧ (∀ i, r2 (p i)=A i) ∧ (∀ i j, Edge p i j ↔ E i j) ∧
      (∀ i j, E i j → d2 (p i) (p j)=L i j) ∧ D=localMatrix p F} := by
  classical
  by_cases hcard : 2 ≤ F.card
  · let T (η : Fin F.card ≃ ↥F) := PolyDist (finRotate F.card)
      (fun i => A (η i).1) (fun i => L (η i).1 (η (finRotate _ i)).1)
    have hT (η : Fin F.card ≃ ↥F) : (T η).Finite := finite_polygon_dist sab hcard _ _
    let U := ⋃ η ∈ (Set.univ : Set (Fin F.card ≃ ↥F)), extendMatrix η '' T η
    have hU : U.Finite := (Set.finite_univ : (Set.univ : Set (Fin F.card ≃ ↥F)).Finite).biUnion
      (fun η _ => (hT η).image _)
    apply ((Set.finite_singleton (0 : V → V → ℝ)).union hU).subset
    rintro D ⟨d,p,hp,hr,he,hl,rfl⟩
    by_cases hF : TwoFace p F
    · right
      obtain ⟨η,x,h,hi,hcy,hR,hD,hA⟩ := chart p F hp hF
      have hh : (fun i j => dist2 (x i) (x j)) ∈ T η := by
        refine ⟨x,h,hi,?_,?_,hA,rfl⟩
        · intro i
          exact (hR i).trans (hr _)
        · intro i
          exact (hD i _).trans (hl _ _ ((he _ _).mp (hcy i)))
      apply Set.mem_biUnion (Set.mem_univ η)
      refine ⟨fun i j => dist2 (x i) (x j),hh,?_⟩
      funext i j
      by_cases hiF : i ∈ F <;> by_cases hjF : j ∈ F
      · simp [extendMatrix,localMatrix,hF,hiF,hjF,hD]
      · simp [extendMatrix,localMatrix,hF,hiF,hjF]
      · simp [extendMatrix,localMatrix,hF,hiF,hjF]
      · simp [extendMatrix,localMatrix,hF,hiF,hjF]
    · left
      funext i j
      simp [localMatrix,hF]
  · apply (Set.finite_singleton (0 : V → V → ℝ)).subset
    rintro D ⟨d,p,hp,hr,he,hl,rfl⟩
    have hf : ¬ TwoFace p F := fun hh => hcard (by have := hh.2.1; omega)
    funext i j
    simp [localMatrix,hf]

theorem winter_finitedness (sab : SabitovInput) (chart : PolygonChartInput)
    (cauchy : CauchyInput) {V : Type} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) (A : V → ℝ) (L : V → V → ℝ) :
    (Realizations E A L).Finite := by
  classical
  let S := Realizations E A L
  let d (G : S) := Classical.choose G.2
  let p (G : S) := Classical.choose (Classical.choose_spec G.2)
  have hp (G : S) : IsPoly (p G) ∧ G.1=gram (p G) ∧
      (∀ i, r2 (p G i)=A i) ∧ (∀ i j, Edge (p G) i j ↔ E i j) ∧
      ∀ i j, E i j → d2 (p G i) (p G j)=L i j :=
    Classical.choose_spec (Classical.choose_spec G.2)
  let faces (G : S) : Finset (Finset V) := Finset.univ.filter (Face (p G))
  let T (F : Finset V) := {D : V → V → ℝ | ∃ (d : ℕ) (p : V → Pt d),
      IsPoly p ∧ (∀ i, r2 (p i)=A i) ∧ (∀ i j, Edge p i j ↔ E i j) ∧
      (∀ i j, E i j → d2 (p i) (p j)=L i j) ∧ D=localMatrix p F}
  have hT (F : Finset V) : (T F).Finite := finite_face_matrices sab chart E A L F
  let C := {D : Finset V → V → V → ℝ | ∀ F, D F ∈ T F}
  have hC : C.Finite := Set.Finite.pi' hT
  let : Finite C := hC
  let code : S → Finset (Finset V) × C := fun G =>
    ⟨faces G, ⟨fun F => localMatrix (p G) F,fun F => by
      obtain ⟨hi,hg,hr,he,hl⟩ := hp G
      exact ⟨d G,p G,hi,hr,he,hl,rfl⟩⟩⟩
  have hc : Function.Injective code := by
    intro G H h
    obtain ⟨hi,hg,hr,he,hl⟩ := hp G
    obtain ⟨hj,hh,hs,hk,hm⟩ := hp H
    have hf : faces G=faces H := congrArg Prod.fst h
    have heq : SameFaces (p G) (p H) := by
      intro F
      have hb : F ∈ faces G ↔ F ∈ faces H := by rw [hf]
      simpa [faces] using hb
    have hloc : ∀ F, localMatrix (p G) F=localMatrix (p H) F := by
      have hv := congrArg (fun c : Finset (Finset V) × C => c.2.1) h
      exact fun F => congrFun hv F
    have hdist := cauchy (p G) (p H) hi hj heq
      (fun i j hE => (hl i j ((he i j).mp hE)).trans (hm i j ((he i j).mp hE)).symm)
      (fun F hF i hi j hj => by
        have hv := congrFun (congrFun (hloc F) i) j
        have hF' := (twoFace_iff heq F).mp hF
        simpa [localMatrix,hF,hF',hi,hj] using hv)
    apply Subtype.ext
    rw [hg,hh]
    exact (gram_congr_iff _ _).mpr ⟨fun i => (hr i).trans (hs i).symm,hdist⟩
  exact @Set.toFinite _ S (Finite.of_injective code hc)

end
end Winter
